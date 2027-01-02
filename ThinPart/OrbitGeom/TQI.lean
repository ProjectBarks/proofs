/-
Copyright 2026 Brandon Barker.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ThinPart.OrbitGeom.TSimp

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G X Y : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X] [MulAction G Y]
  [Fintype Y]

/-- `orb y x = ∑ g, x g • g y`: the equivariant map out of `ℤ[G]` sending `1` to `y`. -/
def orb (y : X → ℤ) : (G → ℤ) →+ (X → ℤ) where
  toFun x := ∑ g : G, x g • ga g y
  map_zero' := by simp
  map_add' x x' := by simp [add_smul, Finset.sum_add_distrib]

theorem orb_app (y : X → ℤ) (x : G → ℤ) : orb y x = ∑ g : G, x g • ga g y := rfl

theorem ga_sum {κ : Type} (g : G) (s : Finset κ) (f : κ → X → ℤ) :
    ga g (∑ i ∈ s, f i) = ∑ i ∈ s, ga g (f i) := map_sum ((pact G X ℤ).op g) _ _

theorem lhom_orb (y : X → ℤ) (Z : AddSubgroup (G → ℤ)) : LHom G Z (orb y) := fun h x _ => by
  change orb y (ga h x) = ga h (orb y x)
  rw [orb_app, orb_app, ga_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
  ext t; simp [pact_app, mul_smul]

variable (G) in
/-- The unit of `ℤ[G]`. -/
def one1 : G → ℤ := fun g => if g = 1 then 1 else 0

theorem orb_one1 (y : X → ℤ) : orb y (one1 G) = y := by simp [orb_app, one1, ga_one]

theorem orb_mem {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) {y : X → ℤ} (hy : y ∈ Z) (x : G → ℤ) :
    orb y x ∈ Z := sum_mem fun g _ => zsmul_mem (hZ g y hy) _

theorem orb_add (y y' : X → ℤ) (x : G → ℤ) : orb (y + y') x = orb y x + orb y' x := by
  simp [orb_app, smul_add, Finset.sum_add_distrib]

theorem orb_zero (x : G → ℤ) : orb (0 : X → ℤ) x = 0 := by simp [orb_app]

theorem orb_sum {κ : Type} (s : Finset κ) (y : κ → X → ℤ) (x : G → ℤ) :
    orb (∑ i ∈ s, y i) x = ∑ i ∈ s, orb (y i) x := by
  induction s using Finset.induction_on with
  | empty => simp [orb_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, orb_add, ih]

theorem orb_nsmul (n : ℕ) (y : X → ℤ) (x : G → ℤ) : orb (n • y) x = n • orb y x := by
  rw [orb_app, orb_app, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [show ga g (n • y) = n • ga g y from map_nsmul _ _ _, smul_comm]

theorem LHom.map_orb {Z : AddSubgroup (G → ℤ)} {f : (G → ℤ) →+ (Y → ℤ)} (hf : LHom G Z f)
    (hZ : Stb G Z) {y : G → ℤ} (hy : y ∈ Z) (x : G → ℤ) : f (orb y x) = orb (f y) x := by
  rw [orb_app, orb_app, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_zsmul, hf g y hy]

theorem orb_orb (y : X → ℤ) (e x : G → ℤ) : orb (orb y e) x = orb y (orb e x) :=
  ((lhom_orb y ⊤).map_orb (fun _ _ _ => trivial) trivial x).symm

theorem orb_one1' (x : G → ℤ) : orb (one1 G) x = x := by
  ext h
  rw [orb_app, Finset.sum_apply]
  simp [one1, pact_app, inv_mul_eq_one, eq_comm]

/-- The left ideal `ℤ[G] e`. -/
abbrev idl' (e : G → ℤ) : AddSubgroup (G → ℤ) := (⊤ : AddSubgroup (G → ℤ)).map (orb e)

theorem stb_top : Stb G (⊤ : AddSubgroup (X → ℤ)) := fun _ _ _ => trivial

theorem stb_idl' (e : G → ℤ) : Stb G (idl' e) := (lhom_orb e ⊤).stb_map stb_top

theorem mem_idl' (e : G → ℤ) : e ∈ idl' e := ⟨one1 G, trivial, orb_one1 e⟩

/-- `e e = n e`. -/
def QI (e : G → ℤ) (n : ℕ) : Prop := n ≠ 0 ∧ orb e e = n • e

theorem QI.fix {e : G → ℤ} {n : ℕ} (h : QI e n) {x : G → ℤ} (hx : x ∈ idl' e) :
    orb e x = n • x := by
  obtain ⟨x, -, rfl⟩ := hx; rw [← orb_orb, h.2, orb_nsmul]

theorem QI.ne {e : G → ℤ} {n : ℕ} (h : QI e n) (h0 : idl' e ≠ ⊥) : e ≠ 0 := by
  rintro rfl; exact h0 ((eq_bot_iff_forall _).2 (by rintro _ ⟨x, -, rfl⟩; exact orb_zero x))

/-- Some combination of the right multiplications by members of `L` is a multiple of that by `e`. -/
def Cov (e : G → ℤ) (L : List ((G → ℤ) × ℕ × ℕ)) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧ ∀ x : G → ℤ, (L.map fun q => q.2.2 • orb q.1 x).sum = m • orb e x

theorem Cov.exists {e x : G → ℤ} {L : List ((G → ℤ) × ℕ × ℕ)} (h : Cov e L) (hx : orb e x ≠ 0) :
    ∃ q ∈ L, orb q.1 x ≠ 0 := by
  obtain ⟨m, hm, h⟩ := h
  by_contra hc
  push Not at hc
  refine hx (eq_zero_of_nsmul' hm ?_)
  rw [← h]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  rw [hc _ hq, smul_zero]

/-- A list of quasi-idempotents generating simple ideals. -/
theorem exists_qis (r : ℕ) : ∀ e n, QI e n → rk (idl' e) = r →
    ∃ L : List ((G → ℤ) × ℕ × ℕ), (∀ q ∈ L, QI q.1 q.2.1 ∧ Simp G (idl' q.1)) ∧ Cov e L := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro e n he hr
  by_cases h0 : idl' e = ⊥
  · exact ⟨[], by simp, 1, one_ne_zero, fun x => by
      rw [(eq_bot_iff_forall _).1 h0 e (mem_idl' e)]; simp [orb_zero]⟩
  rcases simp_or_split (stb_idl' e) h0 with hs | ⟨I, J, hI, hJ, H, hle, hn, r1, r2⟩
  · exact ⟨[(e, n, 1)], by simpa using ⟨he, hs⟩, 1, one_ne_zero, fun x => by simp⟩
  obtain ⟨i, hi, j, hj, hij⟩ := mem_sup.1 (hn e (mem_idl' e))
  have hm : Fintype.card G * n ≠ 0 := mul_ne_zero Fintype.card_ne_zero he.1
  have side : ∀ {I J : AddSubgroup (G → ℤ)} {i j : G → ℤ}, Stb G I → Stb G J →
      (∀ x ∈ I, x ∈ J → x = 0) → I ≤ idl' e → i ∈ I → j ∈ J → i + j = Fintype.card G • e →
      rk I < r → ∃ L : List ((G → ℤ) × ℕ × ℕ), (∀ q ∈ L, QI q.1 q.2.1 ∧ Simp G (idl' q.1)) ∧ Cov i L := by
    intro I J i j hI hJ H hle hi hj hij hr'
    have sub : idl' i ≤ I := by rintro _ ⟨x, -, rfl⟩; exact orb_mem hI hi x
    have hij : orb i i + orb j i = (Fintype.card G * n) • i := by
      rw [← orb_add, hij, orb_nsmul, he.fix (hle hi), mul_smul]
    refine ih _ ((rk_le sub).trans_lt hr') i _ ⟨hm, ?_⟩ rfl
    rw [← hij, H _ ?_ (orb_mem hJ hj i), add_zero]
    rw [eq_sub_of_add_eq' hij]
    exact sub_mem (nsmul_mem hi _) (orb_mem hI hi i)
  obtain ⟨L1, q1, m1, h1, s1⟩ := side hI hJ H.disj (le_sup_left.trans hle) hi hj hij (hr ▸ r1)
  obtain ⟨L2, q2, m2, h2, s2⟩ := side hJ hI H.symm.disj (le_sup_right.trans hle) hj hi
    ((add_comm _ _).trans hij) (hr ▸ r2)
  refine ⟨L1.map (fun q => (q.1, q.2.1, m2 * q.2.2)) ++ L2.map (fun q => (q.1, q.2.1, m1 * q.2.2)),
    fun q hq => ?_, m1 * m2 * Fintype.card G, mul_ne_zero (mul_ne_zero h1 h2) Fintype.card_ne_zero,
    fun x => ?_⟩
  · simp only [List.mem_append, List.mem_map] at hq
    rcases hq with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    exacts [q1 q hq, q2 q hq]
  · rw [mul_smul, ← orb_nsmul, ← hij, orb_add, smul_add, mul_comm m1, mul_smul, ← s1,
      mul_comm m2, mul_smul, ← s2]
    simp [List.map_map, Function.comp_def, List.smul_sum, mul_assoc]

variable (G) in
/-- The coefficient map `z ↦ (g ↦ (g⁻¹ z) x)`. -/
def coef (x : X) : (X → ℤ) →+ (G → ℤ) where
  toFun z g := ga g⁻¹ z x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem lhom_coef (x : X) (Z : AddSubgroup (X → ℤ)) : LHom G Z (coef G x) := fun h z _ => by
  ext g; change z (h⁻¹ • g⁻¹⁻¹ • x) = z ((h⁻¹ * g)⁻¹⁻¹ • x)
  rw [← mul_smul]; simp

/-- Every simple lattice embeds in one of the ideals of a covering list. -/
theorem exists_emb_qi {L : List ((G → ℤ) × ℕ × ℕ)} (hL : Cov (one1 G) L) {Z : AddSubgroup (X → ℤ)}
    (hZ : Simp G Z) : ∃ q ∈ L, ∃ f : (X → ℤ) →+ (G → ℤ), LHom G Z f ∧ InjOn' Z f ∧
      Z.map f ≤ idl' q.1 := by
  obtain ⟨⟨z, hz⟩, hz0⟩ := ne_bot_iff_exists_ne_zero.1 hZ.2.1
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (fun h => hz0 (Subtype.ext h) : z ≠ 0)
  obtain ⟨q, hq, h⟩ := hL.exists (x := coef G x z) fun h => hx (by
    rw [orb_one1'] at h
    have := congrFun h 1
    change ga (1 : G)⁻¹ z x = 0 at this
    rwa [inv_one, ga_one] at this)
  have hf : LHom G Z ((orb q.1).comp (coef G x)) := (lhom_orb _ ⊤).comp (lhom_coef x Z) fun _ _ => trivial
  exact ⟨q, hq, _, hf, hZ.inj hf hz (show orb q.1 (coef G x z) ≠ 0 from h), by rintro _ ⟨w, -, rfl⟩; exact ⟨_, trivial, rfl⟩⟩

end

end OrbitGeom.Tor
