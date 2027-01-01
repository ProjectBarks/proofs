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

public import TernaryKernel.Measure.Haar
public import TernaryKernel.Measure.Cong
public import TernaryKernel.Decay.Kv

/-! # `SL₃(ℚ_v)` as an ambient group with Haar measure -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sh

open ShellLib.Dc ShellLib.Dc.Loc TernaryKernel Finset Topology Filter

noncomputable section

/-- Every homomorphism `SL₃(F) →* ℝ` is trivial. -/
theorem hom_eq_one {F : Type*} [Field F] (φ : SL3 F →* ℝ) (g : SL3 F) : φ g = 1 := by
  rw [← MonoidHom.mem_ker]
  refine (eq_top_of_tv_mem (H := φ.ker) fun i j h c ↦ ?_).ge trivial
  obtain ⟨h1, h2⟩ := third_ne i j h
  have := tv_comm' h1 h2 h c 1
  rw [mul_one] at this
  rw [MonoidHom.mem_ker, ← this]
  have a : φ (tv h1 c) ≠ 0 := ((Group.isUnit _).map φ).ne_zero
  have b : φ (tv h2 1) ≠ 0 := ((Group.isUnit _).map φ).ne_zero
  simp only [map_mul, map_inv]
  field_simp

variable {v : Place}

theorem isCompact_O (v : Place) : IsCompact ((loc v).O : Set (Kv v)) := by
  have : ProperSpace (Kv v) :=
    (@Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (Kv v) _ _ _ (inferInstance : Valued (Kv v) _) inferInstance).mpr
      ⟨inferInstance,
        inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers ℚ)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))⟩
  convert isCompact_closedBall (0 : Kv v) 1 using 1
  ext x
  rw [mem_closedBall_zero_iff, Valued.toNormedField.norm_le_one_iff]; rfl

theorem isOpen_O (v : Place) : IsOpen ((loc v).O : Set (Kv v)) :=
  Valued.isOpen_valuationSubring _

theorem isCompact_kball (i : ℤ) : IsCompact ((loc v).ball i : Set (Kv v)) := by
  have hne := (loc v).pw_ne i
  have e : ((loc v).ball i : Set (Kv v)) = (fun y ↦ ((loc v).pw i)⁻¹ * y) '' (loc v).O := by
    ext x
    refine ⟨fun h ↦ ⟨_, h, inv_mul_cancel_left₀ hne x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    change (loc v).pw i * (((loc v).pw i)⁻¹ * y) ∈ (loc v).O
    rwa [mul_inv_cancel_left₀ hne]
  rw [e]; exact (isCompact_O v).image (by fun_prop)

theorem isOpen_kball (i : ℤ) : IsOpen ((loc v).ball i : Set (Kv v)) :=
  (isOpen_O v).preimage (f := fun y ↦ (loc v).pw i * y) (by fun_prop)

theorem norm_le_of_kball (i : ℤ) : ∃ R : ℝ, ∀ x ∈ (loc v).ball i, ‖x‖ ≤ R :=
  (isCompact_kball (v := v) i).isBounded.exists_norm_le

theorem exists_kball_of_norm (R : ℝ) : ∃ k : ℕ, ∀ x : Kv v, ‖x‖ ≤ R → x ∈ (loc v).ball k := by
  have hp : ‖(v.prime : Kv v)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, valued_prime, ← WithZero.exp_zero,
      WithZero.exp_lt_exp]; omega
  have hp0 : 0 < ‖(v.prime : Kv v)‖ := norm_pos_iff.2 (loc v).ne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (|R| + 1) by positivity) hp
  refine ⟨k, fun x hx ↦ ?_⟩
  rw [mem_ball, pw_nat, loc_p]
  change Valued.v ((v.prime : Kv v) ^ k * x) ≤ 1
  rw [← Valued.toNormedField.norm_le_one_iff, norm_mul, norm_pow]
  rw [lt_div_iff₀ (by positivity)] at hk
  have : 0 ≤ ‖(v.prime : Kv v)‖ ^ k := by positivity
  nlinarith [le_abs_self R]

/-! ### Size -/

/-- `SL₃(ℚ_v)`. -/
abbrev Gv (v : Place) : Type := SL3 (Kv v)

theorem cont_ent (i j : Fin 3) : Continuous fun g : Gv v ↦ mat g i j :=
  (continuous_subtype_val (p := fun A : M3 (Kv v) ↦ A.det = 1)).matrix_elem i j

/-- Size of `g - 1`. -/
def sz (g : Gv v) : ℝ := ∑ i, ∑ j, ‖mat g i j - (1 : M3 (Kv v)) i j‖

theorem ent_le_sz (g : Gv v) (i j : Fin 3) : ‖mat g i j - (1 : M3 (Kv v)) i j‖ ≤ sz g :=
  (single_le_sum (f := fun j ↦ ‖mat g i j - (1 : M3 (Kv v)) i j‖)
    (fun _ _ ↦ norm_nonneg _) (mem_univ j)).trans
  (single_le_sum (f := fun i ↦ ∑ j, ‖mat g i j - (1 : M3 (Kv v)) i j‖)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ i))

theorem cont_sz : Continuous (sz (v := v)) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((cont_ent i j).sub continuous_const).norm

theorem norm_one_le (i j : Fin 3) : ‖(1 : M3 (Kv v)) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem ent_le {g : Gv v} {r : ℝ} (h : sz g ≤ r) (i j : Fin 3) : ‖mat g i j‖ ≤ r + 1 := by
  linarith [norm_sub_norm_le (mat g i j) ((1 : M3 (Kv v)) i j), (ent_le_sz g i j).trans h,
    norm_one_le (v := v) i j]

theorem isCompact_MB (i : ℤ) : IsCompact {g : Gv v | MB (loc v) i (mat g)} :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
    (isCompact_kball (v := v) i).matrix

theorem isOpen_MB {i : ℤ} {f : Gv v → M3 (Kv v)} (hf : ∀ a b, Continuous fun g ↦ f g a b) :
    IsOpen {g | MB (loc v) i (f g)} := by
  simp only [MB, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
    (isOpen_kball i).preimage (hf a b)

theorem exists_bd_of_sz (r : ℝ) : ∃ k, ∀ g : Gv v, sz g ≤ r → Bd (loc v) k g :=
  let ⟨k, hk⟩ := exists_kball_of_norm (v := v) (r + 1)
  ⟨k + k, fun g hg ↦ bd_of_MB fun i j ↦ hk _ (ent_le hg i j)⟩

theorem isCompact_sz (r : ℝ) : IsCompact {g : Gv v | sz g ≤ r} :=
  let ⟨k, hk⟩ := exists_bd_of_sz (v := v) r
  (isCompact_MB k).of_isClosed_subset (isClosed_le cont_sz continuous_const) fun g hg ↦ (hk g hg).1

instance : SecondCountableTopology (Kv v) := by
  have : TopologicalSpace.SeparableSpace (Kv v) :=
    ⟨⟨_, Set.countable_range (algebraMap ℚ (Kv v)),
      IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap ℚ v⟩⟩
  infer_instance

instance : SecondCountableTopology (Gv v) := by
  have : SecondCountableTopology (M3 (Kv v)) :=
    inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → Kv v))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3)
    (R := Kv v)).isInducing.secondCountableTopology

instance : T2Space (Gv v) :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3) (R := Kv v)).isEmbedding.t2Space

instance : Amb (Gv v) where
  ms := borel _
  borel := @BorelSpace.mk _ _ (borel _) rfl
  nrm := sz
  nrm_one := by simp [sz]
  cont_nrm := cont_sz
  compact := isCompact_sz
  perf := hom_eq_one

theorem exists_ball_of_bd (k : ℕ) : ∃ r, ∀ g : Gv v, Bd (loc v) k g → g ∈ ball r :=
  let ⟨r, hr⟩ := exists_ball (isCompact_MB (v := v) k)
  ⟨r, fun _ hg ↦ hr hg.1⟩

theorem isOpen_cong (n : ℕ) : IsOpen (cong (loc v) n : Set (Gv v)) :=
  isOpen_MB (i := -n) (f := fun g ↦ mat g - 1) fun a b ↦ (cont_ent a b).sub continuous_const

theorem exists_cover {S : Set (Gv v)} (hS : IsCompact S) (n : ℕ) :
    ∃ T : Finset (Gv v), ∀ g ∈ S, ∃ t ∈ T, t⁻¹ * g ∈ cong (loc v) n := by
  obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun t : Gv v ↦ (fun g ↦ t⁻¹ * g) ⁻¹' cong (loc v) n)
    (fun t ↦ (isOpen_cong n).preimage (continuous_const_mul _))
    fun g _ ↦ Set.mem_iUnion.2 ⟨g, by simp⟩
  exact ⟨T, fun g hg ↦ by simpa using hT hg⟩

end

end ShellLib.Sh
