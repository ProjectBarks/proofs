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

public import ThinPart.LevelTheory.LvlSys
public import ThinPart.Shared.Core
public import ThinPart.OrbitGeom.SubFix

@[expose] public section

set_option linter.all false

/-!
# The level system of a core

The congruence subgroups of a `Core` are those of its action on `L`, its deep subgroups form
a `LvlSys`, and a bound on the fixed cosets of the preimage of `Γ` in `X` passes to the
image of `X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.openClassical false

namespace LevelTheory

open Matrix Finset Real NumberField Place ThinPart Shared
open scoped Classical

noncomputable section

variable {A : Amb} {P : Arith A} {r : Rat P} {e : ℕ} {E : ℝ} (C : Core r e E)

namespace CoreX

/-- The action of the core on its lattice. -/
def lat : LatRep P.k P.D C.X := LatRep.mk' C.rep C.L C.isLattice.1 C.isLattice.2 C.stab C.det

theorem inPow_iff {v : Plc P.k} {j : ℕ} {y : Vec P.D P.k} :
    InPow C.L v j y ↔ y ∈ (lat C).pw v j := LatRep.locPow_iff (Y := lat C)

theorem agreeAt_iff {v : Plc P.k} {j : ℕ} {a b : Mat P.D P.k} :
    AgreeAt C.L v j a b ↔ (ofPrime v).Dm j ((lat C).cjv v (a - b)) :=
  (LatRep.dm_cjv_iff (Y := lat C)).symm

theorem cg_eq (v : Plc P.k) (j : ℕ) : C.cg v j = (lat C).congAt v j := by
  ext x; rw [C.mem_cg, LatRep.mem_congAt_iff]; rfl

/-- `K v` on `S` and everything elsewhere. -/
def cut (K : Plc P.k → Subgroup C.X) (v : Plc P.k) : Subgroup C.X := if v ∈ C.S then K v else ⊤

theorem cut_of_mem (K : Plc P.k → Subgroup C.X) {v : Plc P.k} (hv : v ∈ C.S) :
    cut C K v = K v := ite_eq_left hv

theorem cut_of_notMem (K : Plc P.k → Subgroup C.X) {v : Plc P.k} (hv : v ∉ C.S) :
    cut C K v = ⊤ := ite_eq_right hv

theorem cut_normal {K : Plc P.k → Subgroup C.X} (h : ∀ v ∈ C.S, (K v).Normal) (v : Plc P.k) :
    (cut C K v).Normal := by
  unfold cut; split_ifs with hv; exacts [h v hv, inferInstance]

/-- The deep subgroups of the core. -/
def sys : LvlSys (lat C) where
  S := C.S
  N := C.N
  sh := cut C C.sh
  dp := cut C C.dp
  shN := cut_normal C C.sh_normal
  dpN := cut_normal C C.dp_normal
  fin v := by unfold cut; split_ifs with hv; exacts [C.dp_fin v hv, by simp]
  sh_le v hv := by rw [cut_of_mem C _ hv, ← cg_eq]; exact C.sh_le v hv
  dp_le v hv := by rw [cut_of_mem C _ hv, cut_of_mem C _ hv]; exact C.dp_le v hv
  deep v hv := by
    rw [cut_of_mem C _ hv, cut_of_mem C _ hv, ← cg_eq]; exact C.deep v hv

theorem sys_sh {v : Plc P.k} (hv : v ∈ C.S) : (sys C).sh v = C.sh v := cut_of_mem C _ hv
theorem sys_dp {v : Plc P.k} (hv : v ∈ C.S) : (sys C).dp v = C.dp v := cut_of_mem C _ hv

theorem mem_W {l : List (Plc P.k)} {x : C.X} :
    x ∈ (sys C).W l ↔ ∀ w ∈ l, w ∈ C.S → x ∈ C.dp w := by
  rw [LvlSys.W, mem_meet]
  refine forall₂_congr fun w _ => ?_
  by_cases hw : w ∈ C.S
  · simp [sys_dp C hw, hw]
  · change x ∈ cut C C.dp w ↔ _
    simp [cut_of_notMem C _ hw, hw]

/-- The preimage of `Γ`. -/
def pre : Subgroup C.X := P.Γ.comap C.proj

theorem mem_pre {x : C.X} : x ∈ pre C ↔ C.proj x ∈ P.Γ := Iff.rfl

theorem mem_pre_of_dp (x : C.X) (h : ∀ v ∈ (sys C).S, x ∈ (sys C).dp v) : x ∈ pre C :=
  C.mem_Γ x fun v hv => sys_dp C hv ▸ h v hv

theorem index_pre : (pre C).index = P.Γ.relIndex C.proj.range := Subgroup.index_comap _ _

theorem index_pre_le (h : r.idx ≠ 0) : (pre C).index ≠ 0 ∧ (pre C).index ≤ r.idx := by
  rw [index_pre]
  exact ⟨relIndex_ne_zero_of_le h C.le_over, Subgroup.relIndex_le_of_le_right C.le_over h⟩

/-- A lift of the `e`-th power. -/
def lift (g : P.Γ) : C.X := (C.pow_mem g (OrbitGeom.le_normz r g.2)).choose

theorem proj_lift (g : P.Γ) : C.proj (lift C g) = (g : A.G) ^ e :=
  (C.pow_mem g (OrbitGeom.le_normz r g.2)).choose_spec

theorem lift_mem (g : P.Γ) : lift C g ∈ pre C := by
  rw [mem_pre, proj_lift]; exact pow_mem g.2 e

theorem rep_eq {x : C.X} {g : P.Γ} (h : C.proj x = g) : C.rep x = r.σ g :=
  P.pr.real_injective A.adm.1 (by rw [(C.real x).2, r.real_eq, h])

theorem rep_lift (g : P.Γ) : C.rep (lift C g) = r.σ (g ^ e) :=
  rep_eq C (g := g ^ e) (proj_lift C g)

theorem lapDet_lift {ι : Type*} [Fintype ι] (t : ι → P.Γ) :
    lapDet (lat C).ρ (fun i => lift C (t i)) = lapDet r.σ fun i => t i ^ e := by
  have h : ∀ g, lap1Mat (lat C).ρ (lift C g) = lap1Mat r.σ (g ^ e) := fun g => by
    rw [lap1Mat, lap1Mat, show (lat C).ρ (lift C g) = _ from rep_lift C g,
      show (lat C).ρ (lift C g)⁻¹ = r.σ (g ^ e)⁻¹ from rep_eq C (by simp [proj_lift])]
  simp only [lapDet, lapMat, h]

/-- Transfer of the bound to the image. -/
theorem sepLe {ι κ : Type} {t : κ → P.Γ} {u : ι → P.Γ} (hu : ∀ i, ∃ j, t j = u i) {a : ℝ}
    (h : FixB ⊤ (pre C) (gen fun i => lift C (u i)) a) :
    OrbitGeom.SepLe (OrbitGeom.fixIn C.proj.range e t) (P.Γ ⊓ C.proj.range) (exp a) := by
  intro H hH hsep
  have : Nonempty C.X := ⟨1⟩
  let f : A.G → C.X := fun δ => if h : δ ∈ C.proj.range then h.choose else 1
  have hf : ∀ δ ∈ H, C.proj (f δ) = δ := fun δ hδ => by
    simp only [f, dite_eq_left (hH δ hδ).1]; exact (hH δ hδ).1.choose_spec
  have hS : gen (fun i => lift C (u i)) ≤ pre C :=
    (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => lift_mem C _)
  rw [← card_image_of_injOn (f := f) fun δ hδ ε hε e' => by rw [← hf δ hδ, e', hf ε hε]]
  refine h _ ⟨forall_mem_image.2 fun δ hδ => (mem_fixSet_iff hS).2 ⟨trivial, fun s hs => ?_⟩,
    forall_mem_image.2 fun δ hδ => forall_mem_image.2 fun ε hε e' => congrArg f ?_⟩
  · have : gen (fun i => lift C (u i)) ≤ conjS (f δ) (pre C) :=
      (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => by
        obtain ⟨j, hj⟩ := hu i
        rw [SetLike.mem_coe, mem_conjS, mem_pre, map_mul, map_mul, map_inv, hf δ hδ, proj_lift,
          ← hj]
        exact ((hH δ hδ).2 j).1)
    exact mem_conjS.1 (this hs)
  · rw [SetLike.mem_coe, mem_pre, map_mul, map_inv, hf δ hδ, hf ε hε] at e'
    exact hsep δ hδ ε hε ⟨e', C.proj.range.mul_mem (C.proj.range.inv_mem (hH δ hδ).1) (hH ε hε).1⟩

theorem sepLe_idx : OrbitGeom.SepLe (OrbitGeom.normz r) C.proj.range (exp E) := fun H hH hsep =>
  (Nat.cast_le.2 (cntLe_relIndex (X := (r.over : Set A.G)) le_rfl C.idx_ne H ⟨hH, hsep⟩)).trans
    ((log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero C.idx_ne))).1 C.idx_le)

/-- The trivial cost of a prime outside `bad`. -/
theorem triv_le {v : Plc P.k} (hv : v ∈ C.S) (hb : v ∉ C.bad) :
    (sys C).triv v ≤ (2 * (A.n * A.n + e) : ℕ) * logq v := by
  have h1 : log ((C.sh v).relIndex (C.cg v 1)) ≤ e :=
    (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (C.sh_idx v hv hb))
  have h2 : (1 / 2 : ℝ) ≤ logq v := by
    have := log_two_gt_d9
    have := log_le_log two_pos (Nat.cast_le (α := ℝ).2 (two_le_absNorm v))
    unfold logq; push_cast at this; linarith
  have h3 : ((P.D * P.D : ℕ) : ℝ) ≤ (A.n * A.n : ℕ) :=
    Nat.cast_le.2 (Nat.mul_le_mul (GapTheory.dim_le_n P) (GapTheory.dim_le_n P))
  rw [LvlSys.triv, sys_sh C hv, ← cg_eq]
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (A.n * A.n)) (logq_nonneg v)
  have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) e)
  have h6 := mul_le_mul_of_nonneg_right h3 (logq_nonneg v)
  push_cast at *; linarith

/-- The trivial cost of the primes in `bad`. -/
theorem sum_triv_bad_le :
    ∑ v ∈ C.S.filter (· ∈ C.bad), (sys C).triv v ≤ (A.n * A.n + 1 : ℕ) * E := by
  have h3 : ((P.D * P.D : ℕ) : ℝ) ≤ (A.n * A.n : ℕ) :=
    Nat.cast_le.2 (Nat.mul_le_mul (GapTheory.dim_le_n P) (GapTheory.dim_le_n P))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left C.bad_le (Nat.cast_nonneg _))
  rw [mul_sum]
  refine (sum_le_sum fun v hv => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (fun v hv => (mem_filter.1 hv).2) fun v _ _ => mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)))
  rw [LvlSys.triv, sys_sh C (mem_filter.1 hv).1, ← cg_eq]
  have := log_natCast_nonneg ((C.sh v).relIndex (C.cg v 1))
  have := logq_nonneg v
  have := mul_le_mul_of_nonneg_right h3 (logq_nonneg v)
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (A.n * A.n))
    (log_natCast_nonneg ((C.sh v).relIndex (C.cg v 1)))
  unfold logNrm; unfold logq at *; push_cast at *; linarith

end CoreX

end

end LevelTheory
