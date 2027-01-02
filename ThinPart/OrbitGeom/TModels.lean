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

public import ThinPart.OrbitGeom.TMass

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

open AddSubgroup Real

variable {G X Y : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X] [MulAction G Y]
  [Fintype Y]

theorem lorb_app (x : G → ℤ) (y : X → ℤ) : lorb x y = orb y x := rfl

theorem LHom.map_orb' {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} (hf : LHom G Z f)
    (hZ : Stb G Z) {y : X → ℤ} (hy : y ∈ Z) (x : G → ℤ) : f (orb y x) = orb (f y) x := by
  rw [orb_app, orb_app, map_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_zsmul, hf g y hy]

/-- An exact mass. -/
def Mass.exact (μ : ∀ {X : Type} [MulAction G X] [Fintype X], AddSubgroup (X → ℤ) → ℝ)
    (add : ∀ {X : Type} [MulAction G X] [Fintype X] {S I J : AddSubgroup (X → ℤ)},
      Stb G I → Stb G J → ISum S I J → μ S = μ I + μ J)
    (map : ∀ {X Y : Type} [MulAction G X] [Fintype X] [MulAction G Y] [Fintype Y]
      {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)},
      Stb G Z → LHom G Z f → InjOn' Z f → μ (Z.map f) = μ Z)
    (cmp : ∀ {X : Type} [MulAction G X] [Fintype X] {Z Z' : AddSubgroup (X → ℤ)},
      Stb G Z → Stb G Z' → Z' ≤ Z → Z'.relIndex Z ≠ 0 → μ Z' = μ Z) : Mass G :=
  ⟨μ, 0, le_rfl, add, map, fun h h' hle h0 => by rw [cmp h h' hle h0]; simp⟩

theorem Mass.eq_of_rel {m : Mass G} (hm : m.K = 0) {Z : AddSubgroup (X → ℤ)}
    {W : AddSubgroup (Y → ℤ)} (hZ : Simp G Z) (hW : Simp G W) (h : Rel G Z W) : m.μ Z = m.μ W := by
  obtain ⟨f, hf, h1, h⟩ := h
  obtain ⟨hi, hle, h0⟩ := Rel.idx hZ hW hf h1 h
  have := m.cmp hW.1 (hf.stb_map hZ.1) hle h0
  rw [hm, zero_mul, abs_nonpos_iff, sub_eq_zero, m.map hZ.1 hf hi] at this
  exact this

theorem ISum.rk {S I J : AddSubgroup (X → ℤ)} (H : ISum S I J) : rk S = rk I + rk J := H.rank

variable (G) in
/-- The rank as an exact mass. -/
def rkM : Mass G := Mass.exact (fun Z => rk Z) (fun _ _ h => by rw [ISum.rk h]; simp)
  (fun _ _ hi => by rw [rk_map _ hi]) fun _ _ hle h0 => by rw [rk_eq_of_idx hle h0]

theorem QI.lorb_lorb {e : G → ℤ} {n : ℕ} (he : QI e n) (z : X → ℤ) :
    orb (orb z e) e = n • orb z e := by rw [orb_orb, he.2, map_nsmul]

/-- The rank of `e Z`. -/
abbrev nu (e : G → ℤ) (Z : AddSubgroup (X → ℤ)) : ℕ := rk (Z.map (lorb e))

theorem lorb_le {e : G → ℤ} {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) : Z.map (lorb e) ≤ Z := by
  rintro _ ⟨z, hz, rfl⟩; exact orb_mem hZ hz e

theorem nu_add {e : G → ℤ} {S I J : AddSubgroup (X → ℤ)} (hI : Stb G I) (hJ : Stb G J)
    (H : ISum S I J) : nu e S = nu e I + nu e J :=
  ISum.rank ⟨by rw [← AddSubgroup.map_sup, H.eq], fun x h h' => H.disj x (lorb_le hI h) (lorb_le hJ h')⟩

theorem nu_map {e : G → ℤ} {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} (hZ : Stb G Z)
    (hf : LHom G Z f) (hi : InjOn' Z f) : nu e (Z.map f) = nu e Z := by
  have : (Z.map f).map (lorb e) = (Z.map (lorb e)).map f := by
    rw [map_map, map_map]; ext y
    exact exists_congr fun z => and_congr_right fun hz => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, lorb_app, lorb_app, hf.map_orb' hZ hz]
  rw [nu, this, rk_map f fun x hx => hi x (lorb_le hZ hx)]

theorem nu_idx (e : G → ℤ) {Z Z' : AddSubgroup (X → ℤ)} (hle : Z' ≤ Z) (h0 : Z'.relIndex Z ≠ 0) :
    nu e Z' = nu e Z :=
  rk_eq_of_idx (map_mono hle) ((IdxLe.map (lorb e) ⟨h0, le_rfl⟩).1)

/-- `nu e` as an exact mass. -/
def nuM (e : G → ℤ) : Mass G := Mass.exact (fun Z => nu e Z) (fun h h' H => by rw [nu_add h h' H]; simp)
  (fun h hf hi => by rw [nu_map h hf hi]) fun _ _ hle h0 => by rw [nu_idx e hle h0]

theorem nu_self_pos {e : G → ℤ} {n : ℕ} (he : QI e n) (hs : Simp G (idl' e)) : 0 < nu e (idl' e) :=
  rk_pos fun h => he.ne hs.2.1 (eq_zero_of_nsmul' he.1 (by
    rw [← he.2]; exact (eq_bot_iff_forall _).1 h _ ⟨e, mem_idl' e, rfl⟩))

theorem rel_of_nu {e : G → ℤ} {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) (h : nu e Z ≠ 0) :
    Rel G (idl' e) Z := by
  obtain ⟨⟨_, x, hx, rfl⟩, h0⟩ := ne_bot_iff_exists_ne_zero.1 (fun h' => h (by rw [nu, h', rk_bot]) :
    Z.map (lorb e) ≠ ⊥)
  exact ⟨orb x, lhom_orb x _, fun z _ => orb_mem hZ hx z, e, mem_idl' e, fun e => h0 (Subtype.ext e)⟩

/-- A complete family of pairwise unrelated models. -/
structure Models (G : Type) [Group G] [Fintype G] where
  κ : Type
  [fin : Fintype κ]
  e : κ → G → ℤ
  n : κ → ℕ
  qi : ∀ i, QI (e i) (n i)
  simp : ∀ i, Simp G (idl' (e i))
  dist : ∀ i j, Rel G (idl' (e i)) (idl' (e j)) → i = j
  cov : ∀ {X : Type} [MulAction G X] [Fintype X] (Z : AddSubgroup (X → ℤ)), Simp G Z →
    ∃ i, Rel G Z (idl' (e i))

attribute [instance] Models.fin

variable (G) in
theorem nonempty_models : Nonempty (Models G) := by
  obtain ⟨L, hL, hc⟩ := exists_qis _ (one1 G) 1 ⟨one_ne_zero, by rw [orb_one1, one_smul]⟩ rfl
  let A : Fin L.length → AddSubgroup (G → ℤ) := fun i => idl' (L.get i).1
  have hA : ∀ i, Simp G (A i) := fun i => (hL _ (List.get_mem L i)).2
  let s : Setoid (Fin L.length) := ⟨fun i j => Rel G (A i) (A j), fun i => Rel.refl (hA i),
    fun {i j} h => Rel.symm (hA i) (hA j) h, fun {i j k} h h' => Rel.trans (hA i) (hA j) (hA k) h h'⟩
  refine ⟨⟨Quotient s, fun q => (L.get q.out).1, fun q => (L.get q.out).2.1,
    fun q => (hL _ (List.get_mem L q.out)).1, fun q => hA q.out, fun i j h => ?_, fun Z hZ => ?_⟩⟩
  · have : (Quotient.mk s i.out) = Quotient.mk s j.out := Quotient.sound h
    rwa [Quotient.out_eq, Quotient.out_eq] at this
  obtain ⟨q, hq, f, hf, hi, hle⟩ := exists_emb_qi hc hZ
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hq
  obtain ⟨⟨z, hz⟩, h⟩ := ne_bot_iff_exists_ne_zero.1 hZ.2.1
  have r : Rel G Z (A i) :=
    ⟨f, hf, fun x hx => hle ⟨x, hx, rfl⟩, z, hz, fun e => h (Subtype.ext (hi z hz e))⟩
  exact ⟨Quotient.mk s i, Rel.trans hZ (hA i) (hA _) r
    (Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s i)).symm)⟩

namespace Models
variable (D : Models G)

abbrev M (i : D.κ) : AddSubgroup (G → ℤ) := idl' (D.e i)

theorem nu_ne {i j : D.κ} (h : i ≠ j) : nu (D.e i) (D.M j) = 0 := by
  by_contra h'; exact h (D.dist i j (rel_of_nu (D.simp j).1 h'))

theorem nu_pos (i : D.κ) : (0 : ℝ) < nu (D.e i) (D.M i) :=
  Nat.cast_pos.2 (nu_self_pos (D.qi i) (D.simp i))

/-- The exact mass with prescribed values on the models. -/
def ext (v : D.κ → ℝ) : Mass G :=
  Mass.exact (fun Z => ∑ i, v i / nu (D.e i) (D.M i) * nu (D.e i) Z)
    (fun h h' H => by simp [nu_add h h' H, mul_add, Finset.sum_add_distrib])
    (fun h hf hi => by simp [nu_map h hf hi]) fun _ _ hle h0 => by simp [nu_idx _ hle h0]

theorem ext_app (v : D.κ → ℝ) (Z : AddSubgroup (X → ℤ)) :
    (D.ext v).μ Z = ∑ i, v i / nu (D.e i) (D.M i) * nu (D.e i) Z := rfl

theorem ext_M (v : D.κ → ℝ) (j : D.κ) : (D.ext v).μ (D.M j) = v j := by
  rw [ext_app, Finset.sum_eq_single j (fun i _ h => by simp [D.nu_ne h]) (by simp),
    div_mul_cancel₀ _ (D.nu_pos j).ne']

/-- Every mass is close to the exact mass with the same values on the models. -/
theorem exists_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : Type} [MulAction G X] [Fintype X]
    (Z : AddSubgroup (X → ℤ)), Stb G Z → ∀ m : Mass G,
      |m.μ Z - (D.ext fun i => m.μ (D.M i)).μ Z| ≤ m.K * B * (rk Z) ^ 2 := by
  choose B hB0 hB using fun i => exists_cmp_model (D.qi i) (D.simp i)
  set C := ∑ i, B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hB0 i
  set c := log (Fintype.card G)
  have hc : 0 ≤ c := log_natCast_nonneg _
  refine ⟨C + c, add_nonneg hC hc, fun {X} _ _ Z => ?_⟩
  induction hr : rk Z using Nat.strong_induction_on generalizing Z with
  | _ r ih =>
  intro hZ m
  set m' := D.ext fun i => m.μ (D.M i)
  have hK := m.K0
  by_cases h0 : Z = ⊥
  · subst h0; rw [m.bot, m'.bot]; simp; positivity
  rcases simp_or_split hZ h0 with hs | ⟨I, J, hI, hJ, H, hle, hn, r1, r2⟩
  · obtain ⟨i, hi⟩ := D.cov Z hs
    rw [m'.eq_of_rel rfl hs (D.simp i) hi, D.ext_M]
    refine (hB i Z hs hi m).trans ?_
    have h1 : B i ≤ C := Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ i)
    have h2 : (1 : ℝ) ≤ r := by exact_mod_cast hr ▸ rk_pos h0
    calc m.K * B i ≤ m.K * (C + c) := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h2)
  · have e1 := ih _ (hr ▸ r1) I rfl hI m
    have e2 := ih _ (hr ▸ r2) J rfl hJ m
    have hS := stb_sup hI hJ
    have hidx := idxLe_of_nsmul (T := I ⊔ J) (S := Z) Fintype.card_ne_zero hn
    have e3 := m.cmp_le hZ hS hle hidx
    rw [Nat.cast_pow, log_pow, m.add hI hJ H] at e3
    change _ ≤ m.K * (rk Z * c) at e3
    have e4 := m'.cmp hZ hS hle hidx.1
    rw [show m'.K = 0 from rfl, zero_mul, abs_nonpos_iff, sub_eq_zero, m'.add hI hJ H] at e4
    have e5 : rk I + rk J = rk Z := by rw [← rk_eq_of_idx hle hidx.1]; exact H.rk.symm
    have p1 : (1 : ℝ) ≤ rk I := by exact_mod_cast (show 1 ≤ rk I by omega)
    have p2 : (1 : ℝ) ≤ rk J := by exact_mod_cast (show 1 ≤ rk J by omega)
    have e6 : (rk Z : ℝ) = rk I + rk J := by exact_mod_cast e5.symm
    rw [← e4, ← hr, e6]
    rw [e6] at e3
    have key : m.K * (C + c) * (rk I) ^ 2 + m.K * (C + c) * (rk J) ^ 2 + m.K * ((rk I + rk J) * c) ≤
        m.K * (C + c) * (rk I + rk J) ^ 2 := by
      have t1 : (rk I + rk J : ℝ) ≤ 2 * rk I * rk J := by nlinarith
      have t2 : c * (rk I + rk J) ≤ (C + c) * (2 * rk I * rk J) :=
        mul_le_mul (by linarith) t1 (by positivity) (by positivity)
      have := mul_le_mul_of_nonneg_left t2 hK
      linarith
    rw [abs_le] at *
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

theorem exact_eq {m : Mass G} (hm : m.K = 0) {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) :
    m.μ Z = (D.ext fun i => m.μ (D.M i)).μ Z := by
  obtain ⟨B, -, h⟩ := D.exists_bound
  have := h Z hZ m
  rwa [hm, zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at this

end Models

end

end OrbitGeom.Tor
