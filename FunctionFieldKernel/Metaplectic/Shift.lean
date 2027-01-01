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

public import FunctionFieldKernel.Metaplectic.Decomp
public import FunctionFieldKernel.Algebra.Place

/-!
# The product formula for the shifts

For `α ∈ D^*` the function `ψ g = δ (α g α⁻¹) - δ g - ∑ shift_v α g` is additive near `1`
on `B`, hence vanishes near `1` by `SemiAb`. When `α` and `g` commute this says that the
shifts sum to zero.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open KernelCore KernelCore.Group Inputs IsDedekindDomain
open KernelCore.Algebra (qinv mul_qinv qinv_mul nrd_qinv val_emb finite_norm_ne_one norm_emb_eq_one_iff)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace Metaplectic

noncomputable section

open Classical

variable {Z : Setup} {X : Completion Z} {q : ℕ}

/-! ## Conjugation -/

/-- Conjugation by `α ∈ D^*`. -/
def cj (α : Z.D) (hα : nrd α ≠ 0) : Z.G →* Z.G where
  toFun g := ⟨α * g.val * qinv α, by
    rw [nrd_mul, nrd_mul, g.norm_eq, nrd_qinv, mul_one, mul_inv_cancel₀ hα]⟩
  map_one' := SL1.ext (by
    change α * 1 * qinv α = 1
    rw [mul_one, mul_qinv hα])
  map_mul' g h := SL1.ext (by
    change α * (g.val * h.val) * qinv α = α * g.val * qinv α * (α * h.val * qinv α)
    rw [show α * g.val * qinv α * (α * h.val * qinv α) =
      α * g.val * (qinv α * α) * h.val * qinv α by simp only [mul_assoc], qinv_mul hα]
    simp only [mul_one, mul_assoc])

variable {α : Z.D} (hα : nrd α ≠ 0)

theorem cj_val (g : Z.G) : (cj α hα g).val = α * g.val * qinv α := rfl

theorem isConj_cj (g : Z.G) : IsConj α g (cj α hα g) := by
  rw [Inputs.IsConj, cj_val, mul_assoc, qinv_mul hα, mul_one]

theorem isConj_loc {g h : Z.G} (hc : IsConj α g h) (v : Place Z.k) :
    IsConj (Z.loc v α) (Z.toLoc v g) (Z.toLoc v h) := by
  change Z.loc v h.val * Z.loc v α = Z.loc v α * Z.loc v g.val
  rw [← map_mul, ← map_mul, hc]

theorem cj_of_comm {g : Z.G} (h : g.val * α = α * g.val) : cj α hα g = g :=
  SL1.ext (by rw [cj_val, ← h, mul_assoc, mul_qinv hα, mul_one])

theorem nrd_loc (v : Place Z.k) (x : Z.D) : nrd (Z.loc v x) = algebraMap Z.k (Kv v) (nrd x) :=
  nrd_qmap _ x

include hα in
theorem nrd_loc_ne (v : Place Z.k) : nrd (Z.loc v α) ≠ 0 := by
  rw [nrd_loc]; exact (map_ne_zero _).2 hα

/-! ## Depth -/

theorem inK_iff {v : Place Z.k} {n : ℕ} {g : Z.Gv v} :
    Z.InK v n g ↔ (locOrd Z.isOrder v).In (uv v ^ n) (g.val - 1) := mem_pow_smul _ n

/-- A common depth for finitely many places. -/
theorem exists_depth (V : Finset (Place Z.k)) (R : Place Z.k → ℕ → Prop)
    (hR : ∀ v ∈ V, ∃ n, ∀ n', n ≤ n' → R v n') : ∃ n, ∀ v ∈ V, ∀ n', n ≤ n' → R v n' := by
  induction V using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v V _ ih =>
    obtain ⟨n, hn⟩ := hR v (Finset.mem_insert_self _ _)
    obtain ⟨m, hm⟩ := ih fun w hw => hR w (Finset.mem_insert_of_mem hw)
    refine ⟨max n m, fun w hw n' h => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hn n' (le_of_max_le_left h)
    · exact hm w hw n' (le_of_max_le_right h)

theorem deepOn_mono {V W : Finset (Place Z.k)} {m n : ℕ} (hV : V ⊆ W) (h : m ≤ n) {g : Z.G}
    (hg : DeepOn Z W n g) : DeepOn Z V m g := fun v hv => inK_mono h (hg v (hV hv))

/-- Conjugation by a unit of the local order preserves depth. -/
theorem cj_deep {v : Place Z.k} {n : ℕ} (h1 : Z.loc v α ∈ Z.Ocomp v)
    (h2 : Z.loc v (qinv α) ∈ Z.Ocomp v) {g : Z.G} (hg : Z.InK v n (Z.toLoc v g)) :
    Z.InK v n (Z.toLoc v (cj α hα g)) := by
  refine inK_iff.2 ?_
  have e' : (Z.toLoc v (cj α hα g)).val - 1 = Z.loc v α * ((Z.toLoc v g).val - 1) *
      Z.loc v (qinv α) := by
    change Z.loc v (α * g.val * qinv α) - 1 = Z.loc v α * (Z.loc v g.val - 1) * _
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_qinv hα, map_one]
  rw [e']
  exact ((inK_iff.1 hg).mul_left h1).mul_right h2

/-! ## Units of the local orders -/

theorem finite_nonunit {x : Z.k} (hx : x ≠ 0) : {v : Place Z.k | v.valuation Z.k x ≠ 1}.Finite :=
  (finite_norm_ne_one hx).subset fun v hv h => hv ((norm_emb_eq_one_iff v x).1 h)

theorem finite_nonint (x : Z.D) : {v : Place Z.k | Z.loc v x ∉ Z.Ocomp v}.Finite :=
  finite_not_mem_cpl (isLat_of_isOrder Z.isOrder) x

theorem vunit_iff (v : Place Z.k) (x : Z.k) :
    VUnit v (algebraMap Z.k (Kv v) x) ↔ v.valuation Z.k x = 1 := by rw [VUnit, val_emb]

/-- The places where `α` is not a unit of the local order. -/
def usupp : Finset (Place Z.k) := ((finite_nonint α).union (finite_nonunit hα)).toFinset

theorem of_notMem_usupp {v : Place Z.k} (h : v ∉ usupp hα) :
    Z.loc v α ∈ Z.Ocomp v ∧ VUnit v (nrd (Z.loc v α)) := by
  rw [usupp, Set.Finite.mem_toFinset, Set.mem_union, not_or] at h
  exact ⟨not_not.1 h.1, by rw [nrd_loc, vunit_iff]; exact not_not.1 h.2⟩

/-- A uniform version of `SemiAb`: one depth kills every character. This follows from the
Baire category theorem in the compact group of all characters. -/
theorem semiAb_unif (hS : SemiAb Z) {V : Finset (Place Z.k)} (hV : ∀ v, Z.Ram v → v ∈ V)
    (m : ℕ) (hq : q.Prime) : ∃ n : ℕ, ∀ φ : Z.G → ZMod q,
      (∀ g h, DeepOn Z V m g → DeepOn Z V m h → φ (g * h) = φ g + φ h) →
      ∀ g, DeepOn Z V n g → φ g = 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let Φ : AddSubgroup (Z.G → ZMod q) :=
    { carrier := {φ | ∀ g h, DeepOn Z V m g → DeepOn Z V m h → φ (g * h) = φ g + φ h}
      zero_mem' := fun _ _ _ _ => (add_zero _).symm
      add_mem' := fun ha hb g h hg hh => by
        simp only [Pi.add_apply, ha g h hg hh, hb g h hg hh]; abel
      neg_mem' := fun ha g h hg hh => by
        simp only [Pi.neg_apply, ha g h hg hh]; abel }
  have hΦ : IsClosed (Φ : Set (Z.G → ZMod q)) := by
    change IsClosed {φ : Z.G → ZMod q | ∀ g h, DeepOn Z V m g → DeepOn Z V m h →
      φ (g * h) = φ g + φ h}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply _)
        ((continuous_apply g).add (continuous_apply h))
  have : CompactSpace Φ := isCompact_iff_compactSpace.1 hΦ.isCompact
  let K : ℕ → AddSubgroup Φ := fun n =>
    { carrier := {φ | ∀ g, DeepOn Z V n g → φ.1 g = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb g hg => by
        change _ + _ = (0 : ZMod q); rw [ha g hg, hb g hg, add_zero]
      neg_mem' := fun ha g hg => by
        change -_ = (0 : ZMod q); rw [ha g hg, neg_zero] }
  have hK : ∀ n, IsClosed (K n : Set Φ) := fun n => by
    change IsClosed {φ : Φ | ∀ g, DeepOn Z V n g → φ.1 g = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply g).comp continuous_subtype_val) continuous_const
  obtain ⟨n, φ₀, h₀⟩ := nonempty_interior_of_iUnion_of_closed hK
    (Set.eq_univ_of_forall fun φ => Set.mem_iUnion.2 (hS V hV m q hq φ.1 φ.2))
  have hO : IsOpen (K n : Set Φ) := (K n).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.1 h₀)
  have : Finite (Φ ⧸ K n) := AddSubgroup.quotient_finite_of_isOpen _ hO
  choose N hN using fun c : Φ ⧸ K n => hS V hV m q hq c.out.1 c.out.2
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨max n M, fun φ hφ g hg => ?_⟩
  let c : Φ ⧸ K n := (⟨φ, hφ⟩ : Φ)
  have h1 : φ g - c.out.1 g = 0 := by
    have := (QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' c)) g
      (deepOn_mono subset_rfl (le_max_left _ _) hg)
    change -c.out.1 g + φ g = 0 at this
    rw [sub_eq_neg_add]; exact this
  rw [sub_eq_zero.1 h1]
  exact hN c g (deepOn_mono subset_rfl ((hM ⟨c, rfl⟩).trans (le_max_right _ _)) hg)

namespace Dec

variable {P : PrimeQuot X q} (D : Dec P)

/-- The local shift on global elements. -/
def sh (v : Place Z.k) (α : Z.D) (g : Z.G) : ZMod q := D.lsh v (Z.loc v α) (Z.toLoc v g)

/-- The sum of the local shifts. -/
def ssum (g : Z.G) : ZMod q := ∑ v ∈ usupp hα ∪ supp g, D.sh v α g

variable {D}

theorem sh_eq_zero {v : Place Z.k} {g : Z.G} (hv : v ∉ usupp hα)
    (hg : Z.InK v 0 (Z.toLoc v g)) : D.sh v α g = 0 := by
  by_cases h : D.Ok v
  · rw [sh, D.lsh_of h]
    exact (D.dat h).shift_unit _ _ (of_notMem_usupp hα hv).1 (of_notMem_usupp hα hv).2 hg
  · exact dite_eq_right h

theorem ssum_eq {T : Finset (Place Z.k)} {g : Z.G} (hT : ∀ v ∉ T, D.sh v α g = 0) :
    D.ssum hα g = ∑ v ∈ T, D.sh v α g := by
  have h1 : ∀ v ∉ usupp hα ∪ supp g, D.sh v α g = 0 := fun v hv =>
    sh_eq_zero hα (fun h => hv (Finset.mem_union_left _ h))
      (inK_of_notMem_supp fun h => hv (Finset.mem_union_right _ h))
  rw [ssum, Finset.sum_subset (Finset.subset_union_left (s₂ := T)) fun v _ hv => h1 v hv,
    Finset.sum_subset (Finset.subset_union_right (s₁ := usupp hα ∪ supp g))
      fun v _ hv => hT v hv]

theorem sh_coc (v : Place Z.k) (g h : Z.G) :
    D.coc v (cj α hα g) (cj α hα h) + D.sh v α g + D.sh v α h =
      D.coc v g h + D.sh v α (g * h) := by
  by_cases hv : D.Ok v
  · simp only [coc, sh, D.lc_of hv, D.lsh_of hv, map_mul]
    exact (D.dat hv).shift_coc _ _ _ _ _ (nrd_loc_ne hα v) (isConj_loc (isConj_cj hα g) v)
      (isConj_loc (isConj_cj hα h) v)
  · simp [coc, sh, lc, lsh, hv]

/-- The defect of conjugation by `α`. -/
def ψ (D : Dec P) (g : Z.G) : ZMod q := D.δ (cj α hα g) - D.δ g - D.ssum hα g

/-- The defect of conjugation by `α` is additive. -/
theorem ψ_mul (hα' : ∀ v ∈ D.B, Z.loc v α ∈ Z.Ocomp v ∧ Z.loc v (qinv α) ∈ Z.Ocomp v)
    {g h : Z.G} (hg : DeepOn Z D.B D.m g) (hh : DeepOn Z D.B D.m h) :
    D.ψ hα (g * h) = D.ψ hα g + D.ψ hα h := by
  let T := usupp hα ∪ supp g ∪ supp h ∪ supp (cj α hα g) ∪ supp (cj α hα h)
  have hT : ∀ v ∉ T, v ∉ usupp hα ∧ Z.InK v 0 (Z.toLoc v g) ∧ Z.InK v 0 (Z.toLoc v h) ∧
      Z.InK v 0 (Z.toLoc v (cj α hα g)) ∧ Z.InK v 0 (Z.toLoc v (cj α hα h)) := fun v hv => by
    simp only [T, Finset.mem_union, not_or] at hv
    exact ⟨hv.1.1.1.1, inK_of_notMem_supp hv.1.1.1.2, inK_of_notMem_supp hv.1.1.2,
      inK_of_notMem_supp hv.1.2, inK_of_notMem_supp hv.2⟩
  have d2 : ∀ x, DeepOn Z D.B D.m x → DeepOn Z D.B D.m (cj α hα x) :=
    fun x hx v hv => cj_deep hα (hα' v hv).1 (hα' v hv).2 (hx v hv)
  simp only [ψ]
  rw [map_mul, δ_mul (T := T) hg hh fun v _ hv => ⟨(hT v hv).2.1, (hT v hv).2.2.1⟩,
    δ_mul (T := T) (d2 g hg) (d2 h hh) fun v _ hv => (hT v hv).2.2.2,
    ssum_eq hα (T := T) (g := g) fun v hv => sh_eq_zero hα (hT v hv).1 (hT v hv).2.1,
    ssum_eq hα (T := T) (g := h) fun v hv => sh_eq_zero hα (hT v hv).1 (hT v hv).2.2.1,
    ssum_eq hα (T := T) (g := g * h) fun v hv => sh_eq_zero hα (hT v hv).1 (mem_Kloc.1 (by
      rw [map_mul]
      exact mul_mem (mem_Kloc.2 (hT v hv).2.1) (mem_Kloc.2 (hT v hv).2.2.1)))]
  have := Finset.sum_congr (s₁ := T) rfl fun v _ => sh_coc (D := D) hα v g h
  simp only [Finset.sum_add_distrib] at this
  linear_combination this

/-- **Product formula for the shifts.** Let `α` be a unit of the local orders on `B`. For
`g` commuting with `α` and close to `1` on `B`, the local shifts sum to zero. The depth
does not depend on `α`. -/
theorem exists_sum_sh (hS : SemiAb Z) : ∃ n : ℕ, ∀ (α : Z.D) (_hα : nrd α ≠ 0),
    (∀ v ∈ D.B, Z.loc v α ∈ Z.Ocomp v ∧ Z.loc v (qinv α) ∈ Z.Ocomp v) →
    ∀ g : Z.G, DeepOn Z D.B n g → g.val * α = α * g.val →
    ∀ T : Finset (Place Z.k), (∀ v ∉ T, D.sh v α g = 0) → ∑ v ∈ T, D.sh v α g = 0 := by
  obtain ⟨n, hn⟩ := semiAb_unif hS D.ram D.m P.prime
  refine ⟨n, fun α hα hα' g hg hc T hT => ?_⟩
  have := hn _ (fun _ _ => ψ_mul (D := D) hα hα') g hg
  simp only [ψ, cj_of_comm hα hc, sub_self, zero_sub, neg_eq_zero] at this
  rwa [← ssum_eq hα hT]

end Dec

end

end Metaplectic
