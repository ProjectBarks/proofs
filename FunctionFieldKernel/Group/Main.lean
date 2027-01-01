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

public import FunctionFieldKernel.Contracts
public import FunctionFieldKernel.Iface.Local
public import FunctionFieldKernel.Iface.Density
public import FunctionFieldKernel.Group.Reduction

/-!
# The contract of `group`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open NumberField IsDedekindDomain

noncomputable section

section Lev

variable {Fc : Type} [Field Fc] [FFld Fc]

theorem dvd_of_ordI_le {I J : Ideal (OInt Fc)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ v : Place Fc, ordI v I ≤ ordI v J) : I ∣ J := by
  classical
  refine (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hJ).2 ?_
  rw [Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ UniqueFactorizationMonoid.normalizedFactors I
  · let v : Place Fc := ⟨p, Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor p hp),
      UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hp⟩
    have := h v
    rwa [ordI_eq v hI, ordI_eq v hJ] at this
  · rw [Multiset.count_eq_zero_of_notMem hp]; exact Nat.zero_le _

theorem prodV_ne_bot (T : Finset (Place Fc)) : prodV T ≠ ⊥ :=
  Finset.prod_ne_zero_iff.2 fun w _ => w.ne_bot

open Classical in
theorem ordI_prodV (T : Finset (Place Fc)) (v : Place Fc) :
    ordI v (prodV T) = if v ∈ T then 1 else 0 := by
  have := ordI_prod T (fun _ => 1) v
  simpa only [pow_one, prodV] using this

end Lev

variable {Z : Setup}

open Classical in
theorem exists_out (l : Z.Lev) (Qv : Finset (Place Z.k)) : ∃ l' : Z.Lev, l'.1 ∣ l.1 ∧
    (∀ v ∈ Qv, expo v l'.1 = 0) ∧ ∀ v ∉ Qv, expo v l'.1 = expo v l.1 := by
  let l' := levOut (Qv : Set (Place Z.k)) l.2.1
  have hin : ∀ v ∈ Qv, ordI v l'.1 = 0 := fun v hv =>
    not_not.1 fun h => l'.2.2 v hv (Ideal.le_of_dvd ((ordI_ne_zero v l'.2.1).1 h))
  have hout : ∀ v ∉ Qv, ordI v l'.1 = ordI v l.1 := fun v hv => ordI_levOut l.2.1 hv
  have hd : l'.1 ∣ l.1 := dvd_of_ordI_le l'.2.1 l.2.1 fun v => by
    by_cases hv : v ∈ Qv
    · rw [hin v hv]; exact Nat.zero_le _
    · exact (hout v hv).le
  refine ⟨⟨l'.1, l'.2.1, fun v hv h => l.2.2 v hv ((Ideal.le_of_dvd hd).trans h)⟩, hd,
    fun v hv => ?_, fun v hv => ?_⟩
  · rw [← ordI_eq v l'.2.1]; exact hin v hv
  · rw [← ordI_eq v l'.2.1, ← ordI_eq v l.2.1]; exact hout v hv

open Classical in
theorem exists_pow (l : Z.Lev) (Qv : Finset (Place Z.k)) (n : ℕ) (hQ : ∀ v ∈ Qv, v ∉ Z.S) :
    ∃ l' : Z.Lev, l'.1 = l.1 * prodV Qv ^ n ∧ (∀ v ∈ Qv, expo v l'.1 = expo v l.1 + n) ∧
      ∀ v ∉ Qv, expo v l'.1 = expo v l.1 := by
  have hP : prodV Qv ^ n ≠ ⊥ := pow_ne_zero n (prodV_ne_bot Qv)
  have hI : l.1 * prodV Qv ^ n ≠ ⊥ := mul_ne_zero l.2.1 hP
  have e : ∀ v, ordI v (l.1 * prodV Qv ^ n) = ordI v l.1 + n * if v ∈ Qv then 1 else 0 :=
    fun v => by rw [ordI_mul v l.2.1 hP, ordI_pow v (prodV_ne_bot Qv), ordI_prodV]
  refine ⟨⟨_, hI, fun v hv h => ?_⟩, rfl, fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := (ordI_ne_zero v hI).2 (Ideal.dvd_iff_le.2 h)
    rw [e, ite_eq_right fun h' => hQ v h' hv, mul_zero, add_zero] at h1
    exact l.2.2 v hv (Ideal.le_of_dvd ((ordI_ne_zero v l.2.1).1 h1))
  · rw [← ordI_eq v hI, ← ordI_eq v l.2.1, e, ite_eq_left hv, mul_one]
  · rw [← ordI_eq v hI, ← ordI_eq v l.2.1, e, ite_eq_right hv, mul_zero, add_zero]

theorem congApi : CongApi Z where
  subgroup v n := ⟨Kloc Z v n, fun _ => mem_Kloc, fun _ _ hc hg =>
    mem_Kloc.2 (conj_inK hc (mem_Kloc.1 hg))⟩
  anti _ _ _ _ h hg := inK_mono h hg
  mem_gammaW _ _ := mem_gammaW_out
  mem_congW _ l _ := mem_congW_out l.2.1
  normal := normal_cong
  finiteIndex := finiteIndex_cong
  cong_anti _ _ h := cong_anti h
  exists_out := exists_out
  exists_pow := exists_pow

open Classical in
theorem api (hO : OrderApi Z) (X : Completion Z) : X.Api where
  mem_gamma _ := (θ_ι_mem_K0.symm.trans mem_K0)
  mem_cong _ _ := (θ_ι_mem_Kl.symm.trans mem_Kl)
  subgroup l := ⟨Kl X l, Set.ext fun _ => mem_Kl, isOpen_Kl l, fun _ hc _ hh =>
    conj_mem_Kl (mem_K0.2 hc) hh⟩
  cong_subgroup l := ⟨normal_cong l, finiteIndex_cong l, (hO.index_le l).2⟩
  dense _ he := closure_mono (by rintro _ ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩)
    (dense_gamma (mem_K0.2 he))
  compact_C := compact_C X
  closed_θ := closed_θ X
  tail _ hU :=
    let ⟨T, hT⟩ := tail hU
    ⟨T.image Subtype.val, fun x hx => hT x
      (fun v hv => (hx v).2 (Finset.mem_image_of_mem _ hv)) fun v _ => (hx v).1⟩
  commute _ g _ hx := commute_incl g hx

/-- The completion of a setup with strong approximation. -/
theorem groupApi (hO : OrderApi Z) (hs : StrongApprox Z) : GroupApi Z :=
  ⟨⟨build hs⟩, unique, C_eq_bot_iff, congApi, api hO⟩

/-- Reduction to a single finite place. -/
theorem reduction' (hZ : Z.InScope Z.S)
    (hs : ∀ S₀ ⊆ Z.S, Z.toAlg.Reduced S₀ → StrongApprox (Z.withS S₀)) : Reduction Z := fun hc =>
  let ⟨S₀, hsub, h0⟩ := exists_reduced_subset hZ
  csp_of_subset hsub hZ.2.2 (hs S₀ hsub h0) (hc S₀ hsub h0)

/-- **The contract of `group`.** -/
theorem group : KernelCore.Contract.Group := fun _ hO =>
  ⟨fun _ hs => groupApi hO hs, fun hZ hs => reduction' hZ hs⟩

end

end KernelCore.Group
