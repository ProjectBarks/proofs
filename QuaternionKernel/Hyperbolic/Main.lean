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

public import QuaternionKernel.Iface.WalkContracts
public import QuaternionKernel.Hyperbolic.Glue

/-!
# The contract `QuaternionKernel.Contract.Hyperbolic`
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open Real

noncomputable section

theorem d_hO_smul {Q : Alg} (g : Q.G) (w : Q.Inf) :
    HInf.d (hO Q) (g • hO Q) w = disp (toGArch Q g w) := by
  rw [hO, smul_o_hArch, HInf.d_o_pt]

theorem norm_qc_arch {Q : Alg} (g : Q.G) (w : Q.Inf) (i : Fin 4) :
    ‖qc (SL1.map (archEmb Q w) g).val i‖ = w.1 (qc g.val i) := by
  change ‖qc (qmap _ g.val) i‖ = _
  rw [qc_qmap, norm_archEmb]

theorem hypApi (Q : Alg) : HypApi Q where
  growth := growth_archB Q
  trace g w := by rw [tr2_toGArch, toC_archEmb]
  coord_le w R := by
    obtain ⟨M, hM⟩ := (archPlace Q w).spl.exists_qc_le R
    refine ⟨M, fun g hg => ?_⟩
    rw [d_hO_smul] at hg
    have h : ∀ i, w.1 (qc g.val i) ≤ M := fun i =>
      (norm_qc_arch g w i) ▸ hM (SL1.map (archEmb Q w) g) hg i
    exact ⟨h 0, h 1, h 2, h 3⟩
  disp_le w M := by
    obtain ⟨R, hR⟩ := (archPlace Q w).spl.exists_disp_le M
    refine ⟨R, fun g h0 h1 h2 h3 => ?_⟩
    rw [d_hO_smul]
    refine hR (SL1.map (archEmb Q w) g) fun i => ?_
    rw [norm_qc_arch]
    fin_cases i
    exacts [h0, h1, h2, h3]
  chain x y := HInf.reflTransGen_dist_le x y one_pos
  flat _ hg :=
    let ⟨h, H, hm⟩ := exists_flat_arch hg
    ⟨h, H, hm, fun w _ hτ => abs_lg_eq H w hτ⟩

theorem hyperbolic : QuaternionKernel.Contract.Hyperbolic := hypApi

/-- Every quadratic `Z² - t Z + 1` has a complex root. -/
theorem exists_complex_root (t : ℂ) : ∃ τ : ℂ, τ ^ 2 - t * τ + 1 = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) (n := 2) two_pos
  exact ⟨(t + d) / 2, by linear_combination hd / 4⟩

/-- An element whose trace lies in windows starting at a positive radius has a flat whose
translation lengths lie in those windows. -/
theorem exists_flat_of_inWin {Q : Alg} {g : Q.G} {R : Q.Inf → ℝ} (hR : ∀ w, 0 < R w)
    (hW : ∀ w : Q.Inf, InWin (R w) (w.1.embedding g.tr)) :
    ∃ h : GArch Q, HInf.InFlatTorus h (toGArch Q g) ∧
      (∀ m : Q.G, m * g = g * m → HInf.InFlatTorus h (toGArch Q m)) ∧
      ∀ w, R w ≤ |HInf.lg h (toGArch Q g) w| ∧ |HInf.lg h (toGArch Q g) w| ≤ R w + 1 := by
  choose τ hτ using fun w : Q.Inf => exists_complex_root (w.1.embedding g.tr)
  obtain ⟨h, H, hl, hm⟩ := exists_flat_of_root τ hτ fun w e => by
    have := (hW w _ (hτ w)).1
    rw [e] at this
    simp at this
    linarith [hR w]
  exact ⟨h, H, hm, fun w => by rw [hl]; exact hW w _ (hτ w)⟩

end

end QuaternionKernel.Hyperbolic
