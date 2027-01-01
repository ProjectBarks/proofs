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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LatticeDecay.Dn.Reach
public import DegreeSixKernel.LatticeDecay.Dn.Cut
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Abundance of the places moving a noncentral quotient of the kernel (Lemmas 4(c), 6 of the written proof) -/

set_option autoImplicit false
set_option linter.all false

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain DegreeSixKernel KernelCore Filter Real
open scoped Topology

/-- **Lemma 6 of the written proof.** If every place outside a finite set `E` and a set `W` of upper
Dirichlet density zero lies in `Mov`, then `Mov` is abundant. -/
theorem abundant_of_thin {Mov : Set ℕ} {W : Set Place} (E : Finset Place)
    (hW : ∀ c : ℝ, 0 < c → ∀ᶠ s in 𝓝[>] (1 : ℝ), zs W s < c * lam s)
    (h : ∀ v : Place, v ∉ W → v ∉ E → v.prime ∈ Mov) : Abundant Mov := by
  classical
  intro m a hm ha A
  have : NeZero m := ⟨hm⟩
  have hδ : (0 : ℝ) < 1 / (Nat.totient m : ℝ) :=
    one_div_pos.2 (Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hm)))
  have hP := NumberField.Chebotarev.hasDirichletDensity_primesCongruent m a
    ((ZMod.isUnit_iff_coprime a m).2 ha)
  filter_upwards [tendsto_log_atTop.eventually (eventually_many E hδ hP hW A),
    eventually_gt_atTop (0 : ℝ)] with Y ⟨F, hF, hF'⟩ hY
  refine ⟨F.image Place.prime, by rwa [Finset.card_image_of_injective _
    KernelCore.Ord.prime_injective], fun p hp => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨h1, h2, h3, h4⟩ := hF' v hv
  rw [lg, Rat.HeightOneSpectrum.absNorm_asIdeal] at h4
  have h1' : Ideal.absNorm v.asIdeal % m = a % m := h1
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at h1'
  exact ⟨h v h2 h3, KernelCore.Ord.prime_prime v, h1',
    (log_le_log_iff (Nat.cast_pos.2 (KernelCore.Ord.prime_prime v).pos) hY).1 h4⟩

end LatticeDecay.Dn

namespace LatticeDecay

/-- The places moving a noncentral quotient of the congruence kernel are abundant. -/
theorem density : KernelCore.Contract.Density := by
  intro Z ⟨hO, hS, hG⟩ hL _ hMP _ X N hN hc
  refine Dn.abundant_of_thin (W := {w | X.InZ N w}) hO.finite_ram.toFinset (fun c hc' => ?_)
    fun v hv hE => ⟨v, rfl, fun h => hE (hO.finite_ram.mem_toFinset.2 h), hv⟩
  by_contra h
  rw [Filter.not_eventually] at h
  exact hc (Dn.central_of_dense hO hS hL hMP (hG.2 X).2 hN hc' (h.mono fun _ => not_lt.1))

end LatticeDecay
end
