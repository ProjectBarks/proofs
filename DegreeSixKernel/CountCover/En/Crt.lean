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
public import DegreeSixKernel.CountCover.En.Loc
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Combining the conditions at several test primes -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace CountCover.En

open CountCover.Cnt (V6)
open CountCover.Disc (redZ)
open Finset

attribute [local instance] Classical.propDecidable

noncomputable section
/-- The residues modulo `v` that are not detecting. -/
def badAt (v : ℕ) [NeZero v] : Finset (V6 (ZMod v)) :=
  if h : v.Prime then haveI := Fact.mk h; univ.filter fun x => x ∉ detSet v else univ

theorem mem_badAt {v : ℕ} [NeZero v] [h : Fact v.Prime] {x : V6 (ZMod v)}
    (hx : ¬ Det (Cnt.sym x)) : x ∈ badAt v := by
  rw [badAt, dite_eq_left h.out]
  exact mem_filter.2 ⟨mem_univ _, fun h' => hx (mem_filter.1 h').2⟩

theorem card_badAt_le {v : ℕ} [NeZero v] [h : Fact v.Prime] (h4 : v % 4 = 1) (hv : 1000 < v) :
    ((badAt v).card : ℝ) ≤ 1999 / 2000 * (v : ℝ) ^ 6 := by
  have h1 := le_card_detSet h4 hv
  have h2 : (badAt v).card + (detSet v).card = v ^ 6 := by
    rw [badAt, dite_eq_left h.out, add_comm]
    have := card_filter_add_card_filter_not (s := (univ : Finset (V6 (ZMod v)))) (· ∈ detSet v)
    rw [filter_mem_eq_inter, univ_inter] at this
    rw [this]
    simp
  have h3 : 2000 * (badAt v).card ≤ 1999 * v ^ 6 := by omega
  have h5 : (2000 : ℝ) * (badAt v).card ≤ 1999 * (v : ℝ) ^ 6 := by exact_mod_cast h3
  linarith

variable (Q : Finset ℕ) (hQ : ∀ v ∈ Q, v.Prime)

theorem crt_coprime (hQ : ∀ v ∈ Q, v.Prime) :
    Pairwise (Function.onFun Nat.Coprime fun v : Q => (v : ℕ)) := fun a b hab =>
  (Nat.coprime_primes (hQ a a.2) (hQ b b.2)).2 fun e => hab (Subtype.ext e)

/-- The Chinese remainder isomorphism for vectors. -/
def crt : V6 (ZMod (∏ v : Q, (v : ℕ))) ≃ ∀ v : Q, V6 (ZMod v) :=
  (Equiv.piCongrRight fun _ => (ZMod.prodEquivPi _ (crt_coprime Q hQ)).toEquiv).trans
    ⟨fun x v i => x i v, fun x i v => x v i, fun _ => rfl, fun _ => rfl⟩

theorem crt_redZ (x : V6 ℤ) (v : Q) : crt Q hQ (redZ _ x) v = redZ v x := by
  ext i
  change ZMod.prodEquivPi _ (crt_coprime Q hQ) (x i) v = (x i : ZMod v)
  rw [map_intCast]; rfl

/-- The residues that are bad at every prime of `Q`. -/
def badSet [∀ v : Q, NeZero (v : ℕ)] : Finset (V6 (ZMod (∏ v : Q, (v : ℕ)))) :=
  (Fintype.piFinset fun v : Q => badAt v).map (crt Q hQ).symm.toEmbedding

theorem mem_badSet [∀ v : Q, NeZero (v : ℕ)] {x : V6 ℤ} (h : ∀ v : Q, redZ v x ∈ badAt v) :
    redZ _ x ∈ badSet Q hQ := by
  rw [badSet, mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
  intro v; rw [crt_redZ]; exact h v

theorem card_badSet_le [∀ v : Q, NeZero (v : ℕ)] (h : ∀ v ∈ Q, v % 4 = 1 ∧ 1000 < v) :
    ((badSet Q hQ).card : ℝ) ≤ (1999 / 2000) ^ Q.card * ((∏ v : Q, (v : ℕ) : ℕ) : ℝ) ^ 6 := by
  rw [badSet, card_map, Fintype.card_piFinset]
  push_cast
  calc ∏ v : Q, ((badAt v).card : ℝ) ≤ ∏ v : Q, (1999 / 2000 * ((v : ℕ) : ℝ) ^ 6) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun v _ =>
          haveI := Fact.mk (hQ v v.2); card_badAt_le (h v v.2).1 (h v v.2).2
    _ = _ := by rw [prod_mul_distrib, prod_const, prod_pow, card_univ, Fintype.card_coe]

end

end CountCover.En
end
