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

public import SuperApproximation.Bounded.ModelKernels
public import SuperApproximation.Expansion.Down

/-!
# The subgroup hierarchy at places

To a subgroup `H` of a finite quotient `G` of `Γ` we attach the span `B H` of the images of
its preimage under a linear representation `φ`. The subgroups `K` that consist of all
elements whose image lies in `B K`, graded by the dimension of `B K`, form a hierarchy.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory

open SuperApproximation Shared Expansion Module

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

section Abstract

variable {Γ G F A : Type*} [Group Γ] [Group G] [Finite G] [Field F] [Ring A] [Algebra F A]
  [FiniteDimensional F A] (π : Γ →* G) (φ : Γ →* A)

variable (F) in
/-- The span of the images of the preimage of `H`. -/
def spanOf (H : Subgroup G) : Submodule F A :=
  Submodule.span F (φ '' (H.comap π : Set Γ))

variable {π φ}

theorem mem_spanOf {H : Subgroup G} {g : Γ} (h : π g ∈ H) : φ g ∈ spanOf F π φ H :=
  Submodule.subset_span ⟨g, h, rfl⟩

theorem spanOf_mono {H K : Subgroup G} (h : H ≤ K) : spanOf F π φ H ≤ spanOf F π φ K :=
  Submodule.span_mono (Set.image_mono (Subgroup.comap_mono h))

theorem mul_mem_spanOf {H : Subgroup G} {x y : A} (hx : x ∈ spanOf F π φ H)
    (hy : y ∈ spanOf F π φ H) : x * y ∈ spanOf F π φ H := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, hh, rfl⟩ := hy
      rw [← map_mul]
      exact mem_spanOf ((H.comap π).mul_mem hg hh)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem pow_mem_spanOf {H : Subgroup G} {x : A} (hx : x ∈ spanOf F π φ H) (n : ℕ) :
    x ^ n ∈ spanOf F π φ H := by
  induction n with
  | zero => rw [pow_zero, ← map_one φ]; exact mem_spanOf (by simp)
  | succ n ih => rw [pow_succ]; exact mul_mem_spanOf ih hx

variable (F π φ) in
/-- The closure of `H`: all elements with a lift whose image lies in `spanOf H`. -/
def sat (H : Subgroup G) : Subgroup G where
  carrier := {x | ∃ g, π g = x ∧ φ g ∈ spanOf F π φ H}
  one_mem' := ⟨1, map_one _, mem_spanOf (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
    exact ⟨g * h, map_mul _ _ _, by rw [map_mul]; exact mul_mem_spanOf hg hh⟩
  inv_mem' := by
    rintro _ ⟨g, rfl, hg⟩
    obtain ⟨n, hn⟩ : ∃ n, π g ^ (n + 1) = 1 :=
      ⟨orderOf (π g) - 1, by
        rw [Nat.sub_add_cancel (orderOf_pos _)]; exact pow_orderOf_eq_one _⟩
    exact ⟨g ^ n, by rw [map_pow, eq_inv_iff_mul_eq_one, ← pow_succ, hn],
      by rw [map_pow]; exact pow_mem_spanOf hg n⟩

theorem le_sat (hπ : Function.Surjective π) (H : Subgroup G) : H ≤ sat F π φ H := by
  intro x hx
  obtain ⟨g, rfl⟩ := hπ x
  exact ⟨g, rfl, mem_spanOf hx⟩

theorem sat_mono {H K : Subgroup G} (h : H ≤ K) : sat F π φ H ≤ sat F π φ K :=
  fun _ ⟨g, hg, h'⟩ => ⟨g, hg, spanOf_mono h h'⟩

theorem spanOf_sat (hπ : Function.Surjective π)
    (hk : ∀ g h, π g = π h → ∀ H : Subgroup G, φ g ∈ spanOf F π φ H → φ h ∈ spanOf F π φ H)
    (H : Subgroup G) : spanOf F π φ (sat F π φ H) = spanOf F π φ H := by
  refine le_antisymm (Submodule.span_le.2 ?_) (spanOf_mono (le_sat hπ H))
  rintro _ ⟨g, ⟨h, e, hh⟩, rfl⟩
  exact hk h g e H hh

theorem sat_sat (hπ : Function.Surjective π)
    (hk : ∀ g h, π g = π h → ∀ H : Subgroup G, φ g ∈ spanOf F π φ H → φ h ∈ spanOf F π φ H)
    (H : Subgroup G) : sat F π φ (sat F π φ H) = sat F π φ H := by
  ext x
  change (∃ g, π g = x ∧ φ g ∈ spanOf F π φ (sat F π φ H)) ↔
    (∃ g, π g = x ∧ φ g ∈ spanOf F π φ H)
  rw [spanOf_sat hπ hk]

theorem conj_mem_spanOf {H : Subgroup G} (c : Γ) {x : A} (hx : x ∈ spanOf F π φ H) :
    φ c * x * φ c⁻¹ ∈ spanOf F π φ (H.map (MulAut.conj (π c)).toMonoidHom) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [← map_mul, ← map_mul]
    exact mem_spanOf ⟨π g, hg, by simp⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem conj_back (H : Subgroup G) (c : G) :
    (H.map (MulAut.conj c).toMonoidHom).map (MulAut.conj c⁻¹).toMonoidHom = H := by
  rw [Subgroup.map_map]
  have : (MulAut.conj c⁻¹).toMonoidHom.comp (MulAut.conj c).toMonoidHom = MonoidHom.id G := by
    ext x; simp [mul_assoc]
  rw [this, Subgroup.map_id]

theorem conj_back' (c : Γ) (x : A) : φ c * (φ c⁻¹ * x * φ c⁻¹⁻¹) * φ c⁻¹ = x := by
  rw [inv_inv, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul,
    mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem sat_conj (c : Γ) {H : Subgroup G} (h : sat F π φ H = H) :
    sat F π φ (H.map (MulAut.conj (π c)).toMonoidHom) =
      H.map (MulAut.conj (π c)).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨g, rfl, hg⟩
    have := conj_mem_spanOf c⁻¹ hg
    rw [map_inv, conj_back, ← map_mul, ← map_mul] at this
    have hm : π (c⁻¹ * g * c⁻¹⁻¹) ∈ H := h ▸ ⟨_, rfl, this⟩
    exact ⟨_, hm, by simp [mul_assoc]⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← h] at hy
    obtain ⟨g, rfl, hg⟩ := hy
    have := conj_mem_spanOf c hg
    rw [← map_mul, ← map_mul] at this
    exact ⟨_, by simp, this⟩

theorem finrank_spanOf_conj (c : Γ) (H : Subgroup G) :
    finrank F (spanOf F π φ (H.map (MulAut.conj (π c)).toMonoidHom)) =
      finrank F (spanOf F π φ H) := by
  have key : ∀ (c : Γ) (H : Subgroup G), finrank F (spanOf F π φ H) ≤
      finrank F (spanOf F π φ (H.map (MulAut.conj (π c)).toMonoidHom)) := by
    intro c H
    let f : spanOf F π φ H →ₗ[F] spanOf F π φ (H.map (MulAut.conj (π c)).toMonoidHom) :=
      LinearMap.codRestrict _ ((LinearMap.mulLeftRight F (φ c, φ c⁻¹)).comp
        (spanOf F π φ H).subtype) fun x => conj_mem_spanOf c x.2
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun x y e => Subtype.ext ?_
    have e' : φ c * x * φ c⁻¹ = φ c * y * φ c⁻¹ := congrArg Subtype.val e
    have := congrArg (fun z => φ c⁻¹ * z * φ c⁻¹⁻¹) e'
    have b : ∀ z : A, φ c⁻¹ * (φ c * z * φ c⁻¹) * φ c⁻¹⁻¹ = z := fun z => by
      simpa using conj_back' (φ := φ) c⁻¹ z
    simpa only [b] using this
  refine le_antisymm ?_ (key c H)
  have := key c⁻¹ (H.map (MulAut.conj (π c)).toMonoidHom)
  rwa [map_inv, conj_back] at this

end Abstract

theorem almostLe_of_le {G : Type*} [Group G] {L : ℕ} {H K : Subgroup G} (hL : 1 ≤ L)
    (h : H ≤ K) : AlmostLe L H K := by
  unfold AlmostLe
  rwa [Subgroup.subgroupOf_eq_top.2 h, Subgroup.index_top]

/-- A linear representation of `Γ` whose images determine membership in the spans of
subgroups of `G`, and in which a subgroup spanning everything is everything, gives a
hierarchy. -/
theorem hier_of_rep {Γ G F A : Type} [Group Γ] [Group G] [Fintype G] [Field F] [Ring A]
    [Algebra F A] [FiniteDimensional F A] (π : Γ →* G) (φ : Γ →* A)
    (hπ : Function.Surjective π)
    (hk : ∀ g h, π g = π h → ∀ H : Subgroup G, φ g ∈ spanOf F π φ H → φ h ∈ spanOf F π φ H)
    (htop : ∀ H : Subgroup G, spanOf F π φ ⊤ ≤ spanOf F π φ H → H = ⊤)
    {L m : ℕ} (hL : 1 ≤ L) (hm : finrank F A ≤ m) (hG : 1 ≤ Fintype.card G)
    (hbt : (⊥ : Subgroup G) ≠ ⊤) :
    Hier G L m := by
  let cls : ℕ → Set (Subgroup G) := fun j =>
    if j = 0 then {⊥} else {K | sat F π φ K = K ∧ K ≠ ⊤ ∧ K ≠ ⊥ ∧
      finrank F (spanOf F π φ K) = j}
  have h0 : cls 0 = {⊥} := ite_eq_left rfl
  have hs : ∀ j, j ≠ 0 → cls j = {K | sat F π φ K = K ∧ K ≠ ⊤ ∧ K ≠ ⊥ ∧
      finrank F (spanOf F π φ K) = j} := fun j hj => ite_eq_right hj
  have hpos : ∀ K : Subgroup G, 0 < finrank F (spanOf F π φ K) ∨ K = ⊤ := by
    intro K
    rcases Nat.eq_zero_or_pos (finrank F (spanOf F π φ K)) with h | h
    · right
      by_contra hne
      have hb : spanOf F π φ K = ⊥ := Submodule.finrank_eq_zero.1 h
      have h1 : (1 : A) ∈ spanOf F π φ K := by
        rw [← map_one φ]; exact mem_spanOf (by simp)
      rw [hb, Submodule.mem_bot] at h1
      refine hne (htop K ?_)
      intro x _
      rw [← one_mul x, h1, zero_mul]
      exact zero_mem _
    · exact Or.inl h
  have hle : ∀ K : Subgroup G, finrank F (spanOf F π φ K) ≤ m := fun K =>
    (Submodule.finrank_le _).trans hm
  have hsat : ∀ H : Subgroup G, H ≠ ⊤ → sat F π φ H ≠ ⊤ := fun H hH e =>
    hH (htop H (by rw [← e, spanOf_sat hπ hk]))
  have hcov : ∀ H : Subgroup G, H ≠ ⊤ → ∃ j ≤ m, ∃ K ∈ cls j, H ≤ K ∧
      (j = 0 ∨ j = finrank F (spanOf F π φ H)) := by
    intro H hH
    by_cases hb : sat F π φ H = ⊥
    · exact ⟨0, Nat.zero_le _, ⊥, by rw [h0]; rfl, hb ▸ le_sat hπ H, Or.inl rfl⟩
    have ht := hsat H hH
    have hp := (hpos H).resolve_right hH
    refine ⟨_, hle H, sat F π φ H, ?_, le_sat hπ H, Or.inr rfl⟩
    rw [hs _ hp.ne']
    exact ⟨sat_sat hπ hk H, ht, hb, by rw [spanOf_sat hπ hk]⟩
  refine ⟨cls, 0, Fin.elim0, h0, by simpa using Real.log_nonneg (by exact_mod_cast hG),
    fun j _ => ?_, fun i => i.elim0, fun H hH => ?_, fun j _ H₁ h₁ H₂ h₂ hne => ?_,
    fun i => i.elim0⟩
  · by_cases hj : j = 0
    · subst hj
      rw [h0]
      refine ⟨?_, ?_⟩
      · rintro H (rfl : H = ⊥) g
        exact Subgroup.map_bot _
      · rintro H (rfl : H = ⊥)
        exact ⟨hbt, fun h => absurd h (lt_irrefl _)⟩
    · rw [hs j hj]
      refine ⟨?_, fun H hH => ⟨hH.2.1, fun _ => hH.2.2.1⟩⟩
      rintro H ⟨a, b, c, d⟩ g
      obtain ⟨g, rfl⟩ := hπ g
      refine ⟨sat_conj g a, fun e => b ?_, fun e => c ?_, (finrank_spanOf_conj g H).trans d⟩
      · rw [← conj_back H (π g), e]
        exact Subgroup.map_top_of_surjective _ (MulAut.conj _).surjective
      · rw [← conj_back H (π g), e, Subgroup.map_bot]
  · obtain ⟨j, hj, K, hK, hle', -⟩ := hcov H hH
    exact ⟨K, Or.inl ⟨j, hj, hK⟩, almostLe_of_le hL hle'⟩
  · have hj : j ≠ 0 := by
      rintro rfl
      rw [h0] at h₁ h₂
      exact hne (h₁.trans h₂.symm)
    rw [hs j hj] at h₁ h₂
    obtain ⟨j', -, K, hK, hle', e⟩ := hcov (H₁ ⊓ H₂) fun e => h₁.2.1 (top_le_iff.1 (e ▸ inf_le_left))
    refine ⟨j', ?_, K, hK, almostLe_of_le hL hle'⟩
    rcases e with rfl | rfl
    · exact Nat.pos_of_ne_zero hj
    rw [← h₁.2.2.2]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (spanOf_mono inf_le_left) ?_)
    intro e
    have e' : spanOf F π φ (H₁ ⊓ H₂) = spanOf F π φ H₂ :=
      Submodule.eq_of_le_of_finrank_eq (spanOf_mono inf_le_right)
        (by rw [e, h₁.2.2.2, h₂.2.2.2])
    apply hne
    rw [← h₁.1, ← h₂.1]
    ext x
    change (∃ g, π g = x ∧ φ g ∈ spanOf F π φ H₁) ↔ (∃ g, π g = x ∧ φ g ∈ spanOf F π φ H₂)
    rw [← e, e']

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : Model q₀ d Ω)

/-- Some positive multiple of every element of `E` is an integral combination of elements
of the image. -/
theorem exists_mult_mem_span {y : QMat M.𝔤.D} (hy : y ∈ M.𝔤.E) :
    ∃ N : ℕ, 0 < N ∧ (N : ℚ) • y ∈ Submodule.span ℤ (Set.range M.A) := by
  have h := M.span y hy
  clear hy
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Submodule.subset_span hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    have := add_mem (nsmul_mem hx b) (nsmul_mem hy a)
    convert this using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
      smul_add, Nat.cast_mul, mul_comm (b : ℚ)]
  | smul c x _ hx =>
    obtain ⟨a, ha, hx⟩ := hx
    refine ⟨c.den * a, Nat.mul_pos c.den_pos ha, ?_⟩
    convert zsmul_mem hx c.num using 1
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
    congr 1
    have : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
    rw [this]; push_cast; ring

/-- For large `p` the reductions of the group span the reductions of `O`. -/
theorem eventually_span_O : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p → ∀ hc : p.Coprime q₀,
    ∀ x ∈ M.𝔤.O, redM p x ∈ Submodule.span (ZMod p) (Set.range (mred M hc)) := by
  set C := M.𝔤.coordO
  have hb : ∀ j, ∃ N : ℕ, 0 < N ∧ (N : ℚ) • (flatV _).symm (C.emb (Pi.single j 1)) ∈
      Submodule.span ℤ (Set.range M.A) := fun j =>
    exists_mult_mem_span M (M.𝔤.mem_EV.1 (C.emb_mem _))
  choose N hN hmem using hb
  refine ⟨∏ j, N j, fun p hp hlt hc x hx => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hxV : flatV _ x ∈ M.𝔤.EV := M.𝔤.mem_EV.2 hx.1
  have hint : IntV (C.co (flatV _ x)) := (C.int _).2 (by rw [C.emb_co _ hxV]; exact fun ij => hx.2 _ _)
  obtain ⟨z, hz⟩ := exists_castV hint
  set P := ∏ j, N j
  have hP : 0 < P := Finset.prod_pos fun j _ => hN j
  have hall : (P : ℚ) • x ∈ Submodule.span ℤ (Set.range M.A) := by
    have e : x = ∑ j, z j • (flatV _).symm (C.emb (Pi.single j 1)) := by
      apply (flatV _).injective
      rw [← C.emb_co _ hxV, ← hz, map_sum]
      conv_lhs => rw [pi_eq_sum_univ' (castV _ z)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, LinearEquiv.apply_symm_apply, map_smul, castV_apply,
        Int.cast_smul_eq_zsmul]
    rw [e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    refine zsmul_mem ?_ _
    obtain ⟨k, hk⟩ : N j ∣ P := Finset.dvd_prod_of_mem N (Finset.mem_univ j)
    rw [hk, Nat.cast_mul, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (hmem j) k
  have hS : ∀ y ∈ Submodule.span ℤ (Set.range M.A), ∃ w : SMat q₀ M.𝔤.D, sqm q₀ _ w = y ∧
      smod hc w ∈ Submodule.span (ZMod p) (Set.range (mred M hc)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact ⟨sA M g, rfl, Submodule.subset_span ⟨g, rfl⟩⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, rfl, hu⟩ := ha
      obtain ⟨v, rfl, hv⟩ := hb
      exact ⟨u + v, map_add _ _ _, by rw [map_add]; exact add_mem hu hv⟩
    | smul c a _ ha =>
      obtain ⟨u, rfl, hu⟩ := ha
      exact ⟨c • u, map_zsmul _ _ _, by rw [map_zsmul]; exact zsmul_mem hu c⟩
  obtain ⟨w, hw, hw'⟩ := hS _ hall
  have hxs := sint_of_intM (q₀ := q₀) hx.2
  have ew : w = P • toS q₀ x := sqm_inj (by
    rw [hw, map_nsmul, sqm_toS hxs, Nat.cast_smul_eq_nsmul])
  rw [ew, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)] at hw'
  rw [redM_eq_smod hc hxs]
  refine (Submodule.smul_mem_iff _ ?_).1 hw'
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hP hlt

end Model

/-- The subgroup hierarchy at places. -/
theorem hier (hS : StrongC) (hP : PlaceSpanC) : HierC := by
  intro q₀ d Ω M
  obtain ⟨p₀, hSt⟩ := hS q₀ d Ω M
  obtain ⟨r, p₁, hP⟩ := hP q₀ d Ω M
  refine ⟨2, r ^ 2, max p₀ p₁, le_rfl, fun p hp hq h0 e he G _ _ π hπ => ?_⟩
  rw [max_lt_iff] at h0
  have : Fact p.Prime := ⟨hp⟩
  have := (hSt.simple p hp hq h0.1 e he G π hπ).1
  obtain ⟨φ, hφ⟩ := hP p hp hq h0.2 e he G π hπ
  refine hier_of_rep (F := ZMod p) (MonoidHom.id G) φ Function.surjective_id
    (fun g h e H hg => by rwa [← show g = h from e]) (fun H hH => hφ H ?_) one_le_two ?_
    Fintype.card_pos bot_ne_top
  · have : spanOf (ZMod p) (MonoidHom.id G) φ H ≤ Submodule.span (ZMod p) (φ '' H) := le_rfl
    refine le_trans (Submodule.span_mono ?_) (hH.trans this)
    rintro _ ⟨g, rfl⟩
    exact ⟨g, Subgroup.mem_top _, rfl⟩
  · simp [Module.finrank_matrix, sq]

end

end ProductTheory
