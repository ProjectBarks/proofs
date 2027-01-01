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

public import QuaternionKernel.Contracts
public import QuaternionKernel.Ideals.Export

/-!
# Lemma 9: the contract
-/

@[expose] public section

namespace QuaternionKernel.Ideals

open Finset Real NumberField Ideal IsDedekindDomain
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped Finset Classical

noncomputable section

variable {k : Type} [Field k] [NumberField k]

lemma cop_prodV_iff {T : Finset (Place k)} {n : Ideal (𝓞 k)} :
    Cop n (prodV T) ↔ ∀ v ∈ T, ¬ n ≤ v.asIdeal := by
  constructor
  · exact fun h v hv hle => h _ v.prime (dvd_iff_le.2 hle) (dvd_prod_of_mem _ hv)
  · intro h q hq hqn hqT
    obtain ⟨v, hv, hqv⟩ := hq.exists_mem_finset_dvd hqT
    rw [associated_iff_eq.1 (hq.associated_of_dvd v.prime hqv)] at hqn
    exact h v hv (le_of_dvd hqn)

lemma unitMod_iff {V : Ideal (𝓞 k)} {a : 𝓞 k} : UnitMod V a ↔ Cop (span {a}) V :=
  ⟨fun h _ hq h1 h2 => h (HeightOneSpectrum.ofPrime hq) (le_of_dvd h2) (dvd_span_singleton.1 h1),
    fun h v hv ha => h _ v.prime (dvd_span_singleton.2 ha) (dvd_iff_le.2 hv)⟩

/-- The shared detector, read in the form used here. -/
def ofShared {T : Finset (Place k)} (D : QuaternionKernel.Detector T) : Detector k D.G where
  V := D.V
  V_ne_zero := D.V_supp.1
  W := prodV T
  W_ne_zero := prod_ne_zero_iff.2 fun v _ => v.ne_bot
  cop_of_cop _ h _ hq h1 h2 := cop_prodV_iff.1 h (HeightOneSpectrum.ofPrime hq)
    (D.V_supp.2 _ (le_of_dvd h2)) (le_of_dvd h1)
  det := D.det
  chi := D.chi
  det_mul a b ha hb h1 h2 := D.det_mul a b ⟨ha, cop_prodV_iff.1 h1⟩ ⟨hb, cop_prodV_iff.1 h2⟩
  chi_mul a b h1 h2 := D.chi_mul a b (unitMod_iff.2 h1) (unitMod_iff.2 h2)
  chi_congr a b h := D.chi_congr a b (unitMod_iff.2 h)
  chi_surj x := (D.chi_surj x).imp fun _ h => ⟨unitMod_iff.1 h.1, h.2⟩
  det_span a ha h := D.det_span a ⟨ha, cop_prodV_iff.1 h⟩

lemma win_mono {v y Y : ℕ} (hv : 5 ≤ v) (hy : 1 ≤ y) (hyY : y ≤ Y) {a b e f : ℝ}
    (hab : a ≤ b) (hef : e ≤ f) :
    (log ((Y : ℝ) / y) + 1) * (a / log v + e * (v : ℝ) ^ kap k * invRoot k y) ≤
      (log ((Y : ℝ) / y) + 1) * (b / log v + f * (v : ℝ) ^ kap k * invRoot k y) := by
  have hlv := (log_pred_ge hv).2
  have hlv0 : 0 < log v := by linarith
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : 0 ≤ log ((Y : ℝ) / y) := log_nonneg ((one_le_div hy0).2 (by exact_mod_cast hyY))
  have : 0 ≤ invRoot k y := rpow_nonneg hy0.le _
  gcongr

/-- **Lemma 9.** -/
theorem ideals : QuaternionKernel.Contract.Ideals := by
  intro k _ _
  obtain ⟨Ca, hCa, ha⟩ := rsum_rough_le k
  obtain ⟨Cb, hCb, hb, hc⟩ := lemma9_explicit.{_, 0} k
  refine ⟨Ca + Cb, kap k, by positivity, fun w Y hw hwY F hF => (ha w Y hw hwY F hF).trans ?_,
    fun v w y Y hv hvw hwy hyY F hF => (hb v w y Y hv hvw hwy hyY F hF).trans
      (win_mono hv (by omega) hyY (by linarith) (by linarith)), fun T D => ?_⟩
  · have := (log_pred_ge hw).2
    have : 0 ≤ log Y := log_natCast_nonneg Y
    gcongr; linarith
  · obtain ⟨E, hE, h⟩ := hc D.G (ofShared D)
    exact ⟨E, hE, fun v w Y hv hvw hwY x F hF => (h v w Y hv hvw hwY x F fun n hn => by
      obtain ⟨h1, h2, h3⟩ := hF n hn
      exact ⟨h1, cop_prodV_iff.2 h2.2, h3⟩).trans
      (win_mono hv (by omega) hwY (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        le_rfl)⟩

end

end QuaternionKernel.Ideals
