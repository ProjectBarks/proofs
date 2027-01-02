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

public import ThinPart.OrbitGeom.TMas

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

/-- An honest retraction of `Z` onto a saturated sublattice. -/
theorem exists_ret {I Z : AddSubgroup (X → ℤ)} (hle : I ≤ Z)
    (hs : ∀ z ∈ Z, ∀ n : ℕ, n ≠ 0 → n • z ∈ I → z ∈ I) :
    ∃ r : Z →+ (X → ℤ), (∀ z, r z ∈ I) ∧ ∀ z : Z, (z : X → ℤ) ∈ I → r z = z := by
  obtain ⟨n, r, hn, h1, h2⟩ := exists_qret I
  let q : (X → ℤ) →+ (X → ℤ) := nsmulAddMonoidHom n - r
  have hq : ∀ z, q z = n • z - r z := fun _ => rfl
  have ker : ∀ z ∈ Z, q z = 0 ↔ z ∈ I := fun z hz => by
    rw [hq, sub_eq_zero]
    exact ⟨fun e => hs z hz n hn (e ▸ h1 z), fun h => (h2 z h).symm⟩
  let q' : Z →ₗ[ℤ] Z.map q := (q.addSubgroupMap Z).toIntLinearMap
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property q' LinearMap.id
    (q.addSubgroupMap_surjective Z)
  have hqs : ∀ y, q (s y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun hs' y)
  refine ⟨(Z.subtype.comp (AddMonoidHom.id Z - (s.comp q').toAddMonoidHom)), fun z => ?_,
    fun z hz => ?_⟩
  · change (z : X → ℤ) - s (q' z) ∈ I
    rw [← ker _ (sub_mem z.2 (s (q' z)).2), map_sub, hqs]; exact sub_self _
  · change (z : X → ℤ) - s (q' z) = z
    rw [show q' z = 0 from Subtype.ext ((ker z z.2).2 hz), map_zero]; simp

/-- **Maschke with bounded index.** -/
theorem exists_compl {I Z : AddSubgroup (X → ℤ)} (hI : Stb G I) (hZ : Stb G Z) (hle : I ≤ Z)
    (hs : ∀ z ∈ Z, ∀ n : ℕ, n ≠ 0 → n • z ∈ I → z ∈ I) :
    ∃ J, Stb G J ∧ J ≤ Z ∧ ISum (I ⊔ J) I J ∧ ∀ z ∈ Z, Fintype.card G • z ∈ I ⊔ J := by
  obtain ⟨r, h1, h2⟩ := exists_ret hle hs
  let a := (pact G X ℤ).sub Z hZ
  let p : Z →+ (X → ℤ) := ∑ g : G, ((pact G X ℤ).op g).comp (r.comp (a.op g⁻¹))
  have hp : ∀ z, p z = ∑ g : G, ga g (r (a g⁻¹ z)) := fun z => sum_app _ _ _
  have pI : ∀ z, p z ∈ I := fun z => by rw [hp]; exact sum_mem fun g _ => hI g _ (h1 _)
  have pfix : ∀ z : Z, (z : X → ℤ) ∈ I → p z = Fintype.card G • (z : X → ℤ) := fun z hz => by
    rw [hp, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun g _ => by rw [h2 _ (hI g⁻¹ _ hz)]; exact ga_ga_inv g _
  have peq : ∀ (h : G) z, p (a h z) = ga h (p z) := fun h z => by
    rw [hp, hp, show ga h (∑ g : G, ga g (r (a g⁻¹ z))) = ∑ g : G, ga h (ga g (r (a g⁻¹ z))) from
      map_sum ((pact G X ℤ).op h) _ _]
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
    rw [Equiv.coe_mulLeft, ga_mul, mul_inv_rev, Act.mul_app, Act.inv_app]
  let d : Z →+ (X → ℤ) := Fintype.card G • Z.subtype - p
  have hd : ∀ z, d z = Fintype.card G • (z : X → ℤ) - p z := fun _ => rfl
  have dZ : ∀ z, d z ∈ Z := fun z => sub_mem (nsmul_mem z.2 _) (hle (pI z))
  refine ⟨d.range, ?_, ?_, ⟨rfl, ?_⟩, fun z hz => ?_⟩
  · rintro g _ ⟨z, rfl⟩
    exact ⟨a g z, by rw [hd, hd, peq, map_sub, map_nsmul]; rfl⟩
  · rintro _ ⟨z, rfl⟩; exact dZ z
  · rintro _ hx ⟨z, rfl⟩
    let w : Z := ⟨p z, hle (pI z)⟩
    have h3 : p (Fintype.card G • z - w) = Fintype.card G • d z := pfix (Fintype.card G • z - w) hx
    rw [map_sub, map_nsmul, pfix w (pI z), sub_self] at h3
    exact eq_zero_of_nsmul' Fintype.card_ne_zero h3.symm
  · exact mem_sup.2 ⟨p ⟨z, hz⟩, pI _, d ⟨z, hz⟩, ⟨_, rfl⟩, add_sub_cancel _ _⟩

theorem rk_add_of_ker {Z : AddSubgroup (X → ℤ)} {f : (X → ℤ) →+ (Y → ℤ)} :
    rk (Z.map f) + rk (Z ⊓ f.ker) = rk Z := by
  obtain ⟨r, h1, h2⟩ := exists_ret (I := Z ⊓ f.ker) (Z := Z) inf_le_left fun z hz n hn h =>
    ⟨hz, eq_zero_of_nsmul' hn (by rw [← map_nsmul]; exact h.2)⟩
  let d : Z →+ (X → ℤ) := Z.subtype - r
  have hd : ∀ z, d z = z - r z := fun _ => rfl
  have H : ISum Z (Z ⊓ f.ker) d.range := ⟨le_antisymm (sup_le inf_le_left (by
      rintro _ ⟨z, rfl⟩; exact sub_mem z.2 (h1 z).1)) fun z hz =>
      mem_sup.2 ⟨r ⟨z, hz⟩, h1 _, _, ⟨⟨z, hz⟩, rfl⟩, add_sub_cancel _ _⟩, by
    rintro _ hx ⟨z, rfl⟩
    let w : Z := ⟨r z, (h1 z).1⟩
    have h3 : r (z - w) = d z := h2 (z - w) hx
    rw [map_sub, h2 w (h1 z)] at h3
    exact h3.symm.trans (sub_self _)⟩
  have inj : InjOn' d.range f := by
    rintro _ ⟨z, rfl⟩ h
    exact H.disj _ ⟨Z.sub_mem z.2 (h1 z).1, h⟩ ⟨z, rfl⟩
  have : d.range.map f = Z.map f := by
    ext y; constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨_, sub_mem z.2 (h1 z).1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, by rw [hd, map_sub, show f (r _) = 0 from (h1 _).2, sub_zero]⟩
  rw [show rk Z = rk (Z ⊓ f.ker) + rk d.range from H.rank, ← this, rk_map f inj, add_comm]

theorem idx_of_rk {S T : AddSubgroup (X → ℤ)} (hle : S ≤ T) (h : rk T ≤ rk S) :
    S.relIndex T ≠ 0 := by
  intro h0
  obtain ⟨n, r, hn, h1, h2⟩ := exists_qret S
  let q : (X → ℤ) →+ (X → ℤ) := nsmulAddMonoidHom n - r
  have e := rk_add_of_ker (Z := T) (f := q)
  have k : T ⊓ q.ker ≤ sat S T := fun z hz =>
    ⟨hz.1, n, hn, by rw [sub_eq_zero.1 (show n • z - r z = 0 from hz.2)]; exact h1 z⟩
  have k1 : rk S ≤ rk (T ⊓ q.ker) := rk_le fun z hz =>
    ⟨hle hz, show n • z - r z = 0 from sub_eq_zero.2 (h2 z hz).symm⟩
  have : T.map q ≠ ⊥ := fun hb => exists_common (fun z hz =>
    (k ⟨hz, (eq_bot_iff_forall _).1 hb _ ⟨z, hz, rfl⟩⟩).2) h0
  exact (Nat.lt_add_of_pos_left (rk_pos this)).not_ge (e.trans_le (h.trans k1))

variable (G) in
/-- A nonzero stable lattice in which every nonzero stable sublattice has finite index. -/
def Simp (Z : AddSubgroup (X → ℤ)) : Prop :=
  Stb G Z ∧ Z ≠ ⊥ ∧ ∀ S ≤ Z, Stb G S → S ≠ ⊥ → S.relIndex Z ≠ 0

theorem Simp.idx {Z S : AddSubgroup (X → ℤ)} (h : Simp G Z) (hle : S ≤ Z) (hS : Stb G S)
    {x : X → ℤ} (hx : x ∈ S) (h0 : x ≠ 0) : S.relIndex Z ≠ 0 :=
  h.2.2 S hle hS fun e => h0 (by simpa [e] using hx)

theorem Simp.inj {Z : AddSubgroup (X → ℤ)} (h : Simp G Z) {f : (X → ℤ) →+ (Y → ℤ)}
    (hf : LHom G Z f) {x : X → ℤ} (hx : x ∈ Z) (h0 : f x ≠ 0) : InjOn' Z f := fun z hz e => by
  by_contra hz0
  have := h.idx inf_le_left (hf.stb_ker h.1) (x := z) ⟨hz, e⟩ hz0
  have e2 : f ((Z ⊓ f.ker).relIndex Z • x) = 0 := (nsmul_mem_of_idx (T := Z ⊓ f.ker) x hx).2
  rw [map_nsmul] at e2; exact h0 (eq_zero_of_nsmul' this e2)

theorem Simp.map {Z : AddSubgroup (X → ℤ)} (h : Simp G Z) {f : (X → ℤ) →+ (Y → ℤ)}
    (hf : LHom G Z f) (hi : InjOn' Z f) : Simp G (Z.map f) := by
  refine ⟨hf.stb_map h.1, fun e => h.2.1 ((eq_bot_iff_forall _).2 fun z hz =>
    hi z hz ((eq_bot_iff_forall _).1 e _ ⟨z, hz, rfl⟩)), fun S hle hS h0 => ?_⟩
  let S' := Z ⊓ S.comap f
  have e : S'.map f = S := le_antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hle hy; exact ⟨z, ⟨hz, hy⟩, rfl⟩
  rw [← e, idx_map_of_inj f inf_le_left hi]
  exact h.2.2 S' inf_le_left (fun g z hz => ⟨h.1 g z hz.1, show f _ ∈ S by
    rw [hf g z hz.1]; exact hS g _ hz.2⟩) fun e' => h0 (by rw [← e, e', AddSubgroup.map_bot])

theorem Simp.of_idx {Z S : AddSubgroup (X → ℤ)} (h : Simp G Z) (hle : S ≤ Z) (hS : Stb G S)
    (h0 : S.relIndex Z ≠ 0) : Simp G S :=
  ⟨hS, fun e => by have := rk_pos h.2.1; rw [← rk_eq_of_idx hle h0, e, rk_bot] at this; omega,
    fun T hT hT' hT0 => fun e => h.2.2 T (hT.trans hle) hT' hT0 (by rw [← relIndex_mul_relIndex T S Z hT hle, e, zero_mul])⟩

/-- Either `Z` is simple or it splits up to index. -/
theorem simp_or_split {Z : AddSubgroup (X → ℤ)} (hZ : Stb G Z) (h0 : Z ≠ ⊥) :
    Simp G Z ∨ ∃ I J, Stb G I ∧ Stb G J ∧ ISum (I ⊔ J) I J ∧ I ⊔ J ≤ Z ∧
      (∀ z ∈ Z, Fintype.card G • z ∈ I ⊔ J) ∧ rk I < rk Z ∧ rk J < rk Z := by
  by_cases h : Simp G Z
  · exact .inl h
  right
  simp only [Simp, hZ, h0, ne_eq, not_false_eq_true, true_and, not_forall, not_not] at h
  obtain ⟨S, hle, hS, hS0, hi⟩ := h
  obtain ⟨J, hJ, hJZ, H, hn⟩ := exists_compl (stb_sat hS hZ) hZ (sat_le S Z)
    fun z hz n hn => mem_sat_of hz hn
  have hle' : sat S Z ⊔ J ≤ Z := sup_le (sat_le S Z) hJZ
  have e : rk (sat S Z ⊔ J) = rk (sat S Z) + rk J := H.rank
  rw [rk_eq_of_idx hle' (idx_ne_zero' Fintype.card_ne_zero hn)] at e
  have p1 := rk_pos hS0
  rw [rk_eq_of_idx (le_sat hle) (idx_sat S Z)] at p1
  have p2 : rk (sat S Z) < rk Z := lt_of_not_ge fun h =>
    mul_ne_zero (idx_sat S Z) (idx_of_rk (sat_le S Z) h)
      ((relIndex_mul_relIndex S _ Z (le_sat hle) (sat_le S Z)).trans hi)
  exact ⟨_, J, stb_sat hS hZ, hJ, H, hle', hn, p2, by omega⟩

end

end OrbitGeom.Tor
