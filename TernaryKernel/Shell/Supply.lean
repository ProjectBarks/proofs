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

public import TernaryKernel.Shell.Base
public import TernaryKernel.Shell.Sup.Crit

/-! # The criterion (Proposition 11) -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel Filter Finset Sup

noncomputable section

variable {Z : Setup}

theorem good_mono (d : Datum Z) {m n : ℕ} (h : m ≤ n) : d.Good m ⊆ d.Good n := by
  rintro g ⟨h1, s, k, l, a, b, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h1, s, k, l, a, b, h2, h3, h4, h5, h6, h7, h8, h9,
    fun h' ↦ h10 (VDeep.mono h' (by exact_mod_cast h))⟩

/-- `d.img` as a homomorphism. -/
def imgHom (d : Datum Z) : Z.Gamma →* SL3 (Kv d.v) :=
  d.M.e.toMonoidHom.comp ((Z.toLoc d.v).comp Z.Gam.subtype)

theorem imgHom_apply (d : Datum Z) (g : Z.Gamma) : imgHom d g = d.img g := rfl

theorem conj_frame {G : Type} [Group G] (x k t : G) :
    (x * k)⁻¹ * (x * t * x⁻¹) * (x * k) = k⁻¹ * t * k := by group

theorem orbit_subset_good (d : Datum Z) {lv : ℕ} {g : Z.Gamma} (hg : g ∈ d.Good lv) :
    Z.orbit g ⊆ d.Good lv := by
  rintro _ ⟨x, y, hx, hy, rfl⟩
  obtain ⟨h1, s, k, l, a, b, h2, h3, h4, h5, h6⟩ := hg
  have key : ∀ t : Z.Gamma, (d.img x * k)⁻¹ * d.img (x * t * x⁻¹) * (d.img x * k) =
      k⁻¹ * d.img t * k := fun t ↦ by
    simp only [← imgHom_apply, map_mul, map_inv]; exact conj_frame _ _ _
  have key' : (d.img x * k)⁻¹ * d.img Z.c * (d.img x * k) = k⁻¹ * d.img Z.c * k := by
    have := key Z.c
    rwa [(commute_c hx).eq, mul_inv_cancel_right] at this
  change (∀ w, w ≠ d.v → Z.InKn w d.mfix (Z.toLoc w (commElt (x * g * y) Z.c : Z.Gamma))) ∧ _
  rw [commElt_orbit g hx hy]
  refine ⟨fun w hw ↦ ?_, x * s * x⁻¹, d.img x * k, l, a, b, h2.map (MulAut.conj x), ?_,
    by rw [key']; exact h4, by rw [key]; exact h5, h6.1, h6.2.1, by rw [key]; exact h6.2.2.1,
    h6.2.2.2⟩
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    exact conj_mem_Ksub (toLoc_mem_Ksub0 x) (h1 w hw)
  · obtain ⟨k', rfl⟩ := d.M.e.surjective k
    have h := mul_mem (toLoc_mem_Ksub0 (v := d.v) x)
      (show k' ∈ Ksub d.v Z 0 from (d.M.mem_K 0 _).1 h3)
    have := (d.M.mem_K 0 _).2 h
    rwa [map_mul] at this

/-- **Supply.** -/
theorem supply : CoreLib.Contract.Supply := by
  intro Z _ hO ⟨μ, c, hc, hμ, heq, hsh⟩ d C D e
  refine supply_abs (p := Z.p.prime) (prime_prime _).one_lt (prime_prime d.v).one_lt d.Good
    (good_mono d) hμ heq (fun κ hκ ↦ ?_) d.k0 C D e
  obtain ⟨c', C', hc', hO⟩ := hO d κ hκ
  refine ⟨c' * c, C', mul_pos hc' hc, ?_⟩
  filter_upwards [hO, hsh] with J ⟨lv, R, hlv, hR, hgood, hdisj⟩ hsh
  refine ⟨lv, hlv, ?_⟩
  have hA : (0 : ℝ) < Z.A J := by exact_mod_cast pow_pos (prime_prime Z.p).pos J
  calc c' * c = c' * (Z.A J : ℝ) ^ 4 * (c / (Z.A J : ℝ) ^ 4) := by field_simp
    _ ≤ R.card * (c / (Z.A J : ℝ) ^ 4) := by gcongr
    _ ≤ ∑ g ∈ R, mass (μ J) (Z.orbit g) := by
      simpa using card_nsmul_le_sum R _ _ fun g hg ↦ hsh g (hgood g hg).2
    _ ≤ _ := sum_mass_le (hμ J) R Z.orbit (fun g hg ↦ orbit_subset_good d (hgood g hg).1)
      fun g hg g' hg' h h1 h2 ↦ hdisj g hg g' hg' (mem_orbit_trans h1 h2)

end

end ShellLib
