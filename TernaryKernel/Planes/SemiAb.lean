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

public import TernaryKernel.Core.Pre
public import TernaryKernel.Core.KneserSpec2
public import TernaryKernel.Planes.MP

/-! # The abelian semilocal congruence subgroup property -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib

open CoreLib OrbitLib TernaryKernel

noncomputable section

/-- **The abelian semilocal congruence subgroup property**, assuming Kneser's core. -/
theorem semiAb_of (hK : KneserCore) : SemiAbL := by
  classical
  intro Z hO hA hL V m q hq φ hφ
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨V₀, m₀, hcore⟩ := hK Z hO hA
  let A := Dsub Z V m
  let M := QSemilocal.kerOn A φ fun g hg h hh => hφ g h hg hh
  have h0 : φ 1 = 0 := (one_mem M).2
  have hinv : ∀ g ∈ A, φ g⁻¹ = -φ g := fun g hg => by
    have := hφ g g⁻¹ hg (inv_mem hg)
    rw [mul_inv_cancel, h0] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  let W : Finset Place := (V₀ ∪ ramS Z ∪ V).erase Z.p
  obtain ⟨d, hd⟩ := QLib.semiAb (hSetup Z) (hBg Z) W
    (fun v hv => Finset.mem_erase.2 ⟨fun e => not_mem_ramS (Z := Z) (e ▸ mem_ramS.2 hv),
      Finset.mem_union_left _ (Finset.mem_union_right _ (mem_ramS.2 hv))⟩)
    (m + shift Z) q hq (fun u => φ (hHom Z u)) fun u w hu hw => by
      have lift : ∀ u, QInputs.DeepOn (hSetup Z) W (m + shift Z) u → hHom Z u ∈ A :=
        fun u hu v hv => by
          by_cases hp : v = Z.p
          · subst hp; exact inK_at_p _ _
          · exact deep_of_h hu v (Finset.mem_erase.2 ⟨hp, Finset.mem_union_right _ hv⟩)
      simp only [map_mul]
      exact hφ _ _ (lift u hu) (lift w hw)
  obtain ⟨n, hn⟩ := hcore (V ∪ W ∪ V₀) Finset.subset_union_right
    (max m m₀) (le_max_right _ _) (max m (d + shift Z)) M
    (fun u hu x hx => by
      have hu' : u ∈ A := deep_anti (le_max_left _ _) (deep_sub (Finset.subset_union_left.trans Finset.subset_union_left) hu)
      have hux := mul_mem hu' hx.1
      refine ⟨mul_mem hux (inv_mem hu'), ?_⟩
      rw [hφ _ _ hux (inv_mem hu'), hφ _ _ hu' hx.1, hx.2, hinv u hu']; simp)
    fun h hh hdep => by
      obtain ⟨u, rfl⟩ := (mem_range_hHom h).2 hh
      exact ⟨deep_anti (le_max_left _ _) (deep_sub (Finset.subset_union_left.trans Finset.subset_union_left) hdep),
        hd u (deep_to_h (Finset.notMem_erase _ _)
          (deep_anti (le_max_right _ _) (deep_sub (Finset.subset_union_right.trans Finset.subset_union_left) hdep)))⟩
  let r : ZMod q → Z.G := fun c => if h : ∃ y ∈ A, φ y = c then h.choose else 1
  have hcov : FinCov A M := by
    refine ⟨Finset.univ.image r, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
      simp only [r]; split_ifs with h
      exacts [h.choose_spec.1, one_mem _]
    · have hex : ∃ y ∈ A, φ y = φ x := ⟨x, hx, rfl⟩
      refine ⟨r (φ x), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      simp only [r, dite_eq_left hex]
      obtain ⟨h1, h2⟩ := hex.choose_spec
      exact ⟨mul_mem (inv_mem h1) hx, by rw [hφ _ _ (inv_mem h1) hx, hinv _ h1, h2]; simp⟩
  exact ⟨max m n, fun g hg => (drop_places hA hL (W := W ∪ V₀)
    (hcov.mono fun _ h => deep_anti (le_max_left m n) h)
    (fun g h h' => hn g fun v hv => deep_anti (le_max_right m n)
      (fun w hw => by
        simp only [Finset.mem_union] at hw
        rcases hw with (hw | hw) | hw
        exacts [h w hw, h' w (Finset.mem_union_left _ hw), h' w (Finset.mem_union_right _ hw)]) v hv) g hg).2⟩

end

end PlaneLib
