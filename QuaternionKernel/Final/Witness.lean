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

public import QuaternionKernel.Final.Instances
public import QuaternionKernel.Algebra.Main
public import QuaternionKernel.Detect.Main
public import QuaternionKernel.Group.Main

/-!
# The witnesses
-/

@[expose] public section

namespace QuaternionKernel.Final

/-- Strong approximation passes from `S₀` to a larger set `S`. -/
theorem approx_of_subset {Z : Setup} {S₀ : Finset (Place Z.k)} (hsub : S₀ ⊆ Z.S)
    (hs : StrongApprox (Z.withS S₀)) : StrongApprox Z := by
  classical
  intro T g l
  let up : Z.Out → (Z.withS S₀).Out := fun v => ⟨v.1, fun h => v.2 (hsub h)⟩
  let g' : ∀ v : (Z.withS S₀).Out, Z.Gv v.1 := fun v => if h : v.1 ∈ Z.S then 1 else g ⟨v.1, h⟩
  obtain ⟨x, hx, hx'⟩ := hs (T.image up) g' ⟨l.1, l.2.1, fun v hv => l.2.2 v (hsub hv)⟩
  refine ⟨x, fun v hv => ?_, fun v hv => hx' (up v) fun h => ?_⟩
  · have e : g' (up v) = g v := dite_eq_right v.2
    rw [← e]
    exact hx (up v) (Finset.mem_image_of_mem _ hv)
  · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h
    have : w = v := Subtype.ext (congrArg (fun u : (Z.withS S₀).Out => u.1) e)
    exact hv (this ▸ hw)

theorem completionsExist (hA : Contract.Approx) : CompletionsExist := fun _ hZ =>
  let ⟨_, hsub, h0⟩ := QuaternionKernel.Group.exists_reduced_subset hZ
  ⟨QuaternionKernel.Group.build (approx_of_subset hsub (hA _ h0 (QuaternionKernel.Algebra.orderApi _)))⟩

open NumberField in
/-- A class whose signs are inconsistent is empty. -/
theorem cons_of_mem {k : Type} [Field k] [NumberField k] {r : ℕ} {b : Fin r → 𝓞 k}
    {ε : Fin r → Bool} {v : Place k} (hv : v ∈ QuaternionKernel.Detect.Cls b ε) : QuaternionKernel.Detect.Cons b ε := by
  intro T hT
  rw [← QuaternionKernel.Detect.par_eq_zero_iff, ← QuaternionKernel.Detect.resSq_prod_iff hv]
  rcases hT with hT | hT
  · exact QuaternionKernel.Detect.resSq_of_isSquare hT
  · have hm : (-1 : 𝓞 k) ∉ v.asIdeal := fun h =>
      v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using neg_mem h))
    have hp := (QuaternionKernel.Detect.chi_prod T b fun i _ => (hv.2.2 i).1).1
    have e := QuaternionKernel.Detect.chi_mul hm hp
    have h3 : QuaternionKernel.Detect.ResSq v (-1 * ∏ i ∈ T, b i) :=
      QuaternionKernel.Detect.resSq_of_isSquare (by simpa using hT)
    by_contra hn
    rw [QuaternionKernel.Detect.chi, ite_eq_left h3, QuaternionKernel.Detect.chi, ite_eq_left hv.2.1, QuaternionKernel.Detect.chi,
      ite_eq_right hn] at e
    norm_num at e

/-- Every Frobenius class, with `S` and `Ram` removed, is admitted. -/
theorem admits_sdiff (Z : Setup) (F : Frob Z.k) :
    Z.Admits F (F.places \ ((Z.S : Set (Place Z.k)) ∪ {v | Z.Ram v})) :=
  ⟨fun _ h => h.1, (Z.S.finite_toSet.union (QuaternionKernel.Algebra.finiteRam Z.toAlg)).subset
      fun _ hv => not_not.1 fun h => hv.2 ⟨hv.1, h⟩,
    fun _ hv => not_or.1 hv.2⟩

open NumberField in
/-- The nontrivial Frobenius class of `k(i, √n)` over `k(i)`, for a suitable `n`. -/
theorem exists_admits (Z : Setup) :
    ∃ (F : Frob Z.k) (W : Set (Place Z.k)), (∃ i, F.sq i = false) ∧ Z.Admits F W := by
  obtain ⟨v, n, h2, -, hn, hns, hm⟩ := exists_nonsq_nat Z.k
  let F : Frob Z.k := ⟨1, fun _ => n, fun _ => false, fun _ h => hn (h ▸ zero_mem _),
    cons_of_mem (v := v) ⟨h2, hm, fun _ => ⟨hn, iff_of_false hns Bool.false_ne_true⟩⟩⟩
  exact ⟨F, _, ⟨(0 : Fin 1), rfl⟩, admits_sdiff Z F⟩

theorem properSubgroup : ProperSubgroup := fun Z _ =>
  let ⟨l, hl⟩ := (QuaternionKernel.Algebra.orderApi Z).proper
  ⟨Z.cong l, QuaternionKernel.Group.finiteIndex_cong l, hl⟩

theorem witness (hA : Contract.Approx) (hI : InfiniteCong) : Witness :=
  ⟨⟨QuaternionKernel.Algebra.presentation, QuaternionKernel.Algebra.existsMaxOrder⟩, completionsExist hA,
    fun _ => QuaternionKernel.Group.unique, properSubgroup, hI, instances⟩

end QuaternionKernel.Final
