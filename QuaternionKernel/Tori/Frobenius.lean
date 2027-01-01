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

public import QuaternionKernel.Tori.Valuation
public import QuaternionKernel.Detect.Moving

/-!
# Choosing places that force independence from a Frobenius class
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open NumberField IsDedekindDomain

namespace Inputs.Tor

open QuaternionKernel
open QuaternionKernel.Detect (FrobClass Consistent infinite_not_resSq resSq_of_sqAt)

noncomputable section

open Classical

variable {K : Type} [Field K] [NumberField K] (F : Frob K)

/-- The radicands of `F`, with `-1`. -/
def fb : Option (Fin F.r) → 𝓞 K := fun o => o.elim (-1) F.b

/-- The signs of `F`. -/
def fe : Option (Fin F.r) → Bool := fun o => o.elim true F.sq

theorem consistent_fb : Consistent (fb F) (fe F) := by
  let b' : Option (Fin F.r) → 𝓞 K := fun o => o.elim (-1) F.b
  let ε' : Option (Fin F.r) → Bool := fun o => o.elim true F.sq
  change Consistent b' ε'
  refine ⟨fun o => ?_, fun T hT => ?_⟩
  · cases o
    · exact neg_ne_zero.2 one_ne_zero
    · exact F.ne_zero _
  have hsplit : ∏ o ∈ T, b' o = (if none ∈ T then -1 else 1) * ∏ i ∈ T.eraseNone, F.b i := by
    rw [show ∏ i ∈ T.eraseNone, F.b i = ∏ o ∈ T.erase none, b' o by
      rw [← Finset.map_some_eraseNone, Finset.prod_map]; rfl]
    split_ifs with h
    · exact (Finset.mul_prod_erase T b' h).symm
    · rw [Finset.erase_eq_of_notMem h, one_mul]
  have hcard : (T.filter fun o => ε' o = false).card =
      (T.eraseNone.filter fun i => F.sq i = false).card := by
    rw [← Finset.card_map (s := T.eraseNone.filter _) Function.Embedding.some]
    apply congrArg; ext o; cases o <;> simp [ε']
  rw [hcard]
  refine F.consistent _ ?_
  rw [hsplit] at hT
  split_ifs at hT
  · right; simpa using hT
  · left; simpa using hT

theorem mem_places {v : QuaternionKernel.Place K} (h : v ∈ FrobClass (fb F) (fe F)) : v ∈ F.places :=
  ⟨h.1, (h.2 none).2.2 rfl, fun i => h.2 (some i)⟩

/-- Places at which the nonsquare products of the radicands are nonsquares. -/
theorem exists_detect (hS : SqCriteria K) (A : Finset (QuaternionKernel.Place K)) :
    ∃ V0 : Finset (QuaternionKernel.Place K), (∀ v ∈ V0, v ∉ A ∧ OddRes v) ∧
      ∀ d c : K, ¬ IsSquare d → (∀ v ∈ V0, LocSq v d) → IsSquare (d * c) → c ≠ 0 →
        ∀ T, ¬ IsSquare (c * ((∏ i ∈ T, fb F i : 𝓞 K) : K)) := by
  let p : Finset (Option (Fin F.r)) → 𝓞 K := fun T => ∏ i ∈ T, fb F i
  have hp0 : ∀ T, ((p T : 𝓞 K) : K) ≠ 0 := fun T => by
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun i _ => (consistent_fb F).1 i
  have key : ∀ T, ∃ W : Finset (QuaternionKernel.Place K), (∀ v ∈ W, v ∉ A ∧ OddRes v) ∧
      (¬ IsSquare ((p T : 𝓞 K) : K) → ∃ v ∈ W, p T ∉ v.asIdeal ∧ ¬ ResSq v (p T)) := fun T => by
    by_cases h : IsSquare ((p T : 𝓞 K) : K)
    · exact ⟨∅, by simp, fun h' => absurd h h'⟩
    obtain ⟨v, ⟨⟨h2, hv⟩, hn⟩, hA⟩ := ((infinite_not_resSq h).sdiff A.finite_toSet).nonempty
    exact ⟨{v}, by simpa using ⟨hA, h2⟩, fun _ => ⟨v, Finset.mem_singleton_self v, hv, hn⟩⟩
  choose W hW hW' using key
  refine ⟨Finset.univ.biUnion W, fun v hv => ?_, fun d c hdn hd hc hc0 T hT => ?_⟩
  · obtain ⟨T, -, hT⟩ := Finset.mem_biUnion.1 hv
    exact hW T v hT
  have hdp : IsSquare (d * ((p T : 𝓞 K) : K)) := by
    obtain ⟨x, hx⟩ := hc; obtain ⟨y, hy⟩ := hT
    refine ⟨x * y / c, ?_⟩
    change c * ((p T : 𝓞 K) : K) = _ at hy
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hc0 hc0)]
    linear_combination (c * ((p T : 𝓞 K) : K)) * hx + (x * x) * hy
  by_cases h : IsSquare ((p T : 𝓞 K) : K)
  · exact hdn (QuaternionKernel.Detect.isSquare_of_mul (hp0 T) h hdp)
  obtain ⟨v, hv, hpv, hn⟩ := hW' T h
  exact hn (resSq_of_sqAt hpv hdp ((hS.sqAt v (hW T v hv).2 d).2
    ⟨fun h0 => hdn (h0 ▸ IsSquare.zero), hd v (Finset.mem_biUnion.2 ⟨T, Finset.mem_univ _, hv⟩)⟩))

end

end Inputs.Tor
