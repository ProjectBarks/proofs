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

public import OddDegreeKernel.AbelianLayers.Site
public import OddDegreeKernel.AbelianLayers.Exist
import all OddDegreeKernel.AbelianLayers.Site

/-! # Exclusion of abelian layers -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.AB

noncomputable section

open OddDegreeKernel Inputs NA Filter Topology

variable {Z : Setup}

/-- Split off the primes of `Q` from `N`. -/
theorem exists_strip (Q : Finset Place) {N : ℕ} (hN : N ≠ 0) :
    ∃ m : ℕ, m ∣ N ∧ (∀ v ∈ Q, ¬ v.prime ∣ m) ∧
      ∀ k, N ≤ k → N ∣ m * ∏ v ∈ Q, v.prime ^ k := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨N, dvd_rfl, by simp, fun _ _ => by simp⟩
  | insert v Q hv ih =>
    obtain ⟨m, hmN, hcop, hdvd⟩ := ih
    have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero hN hmN
    refine ⟨_, (Nat.ordCompl_dvd m v.prime).trans hmN, fun w hw => ?_, fun k hk => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Nat.not_dvd_ordCompl (prime_prime w) hm
      · exact fun h => hcop w hw (h.trans (Nat.ordCompl_dvd m _))
    · have hf : m.factorization v.prime ≤ k :=
        (Nat.factorization_lt _ hm).le.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hmN).trans hk)
      refine (hdvd k hk).trans ?_
      rw [Finset.prod_insert hv]
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m v.prime]
      rw [mul_comm (v.prime ^ m.factorization v.prime), mul_assoc]
      exact mul_dvd_mul_left _ (mul_dvd_mul_right (pow_dvd_pow _ hf) _)

/-- A datum on the same places whose level is a multiple of `N`. -/
theorem exists_datum_dvd (d : Datum Z) {N : ℕ} (hN : N ≠ 0) :
    ∃ d' : Datum Z, d'.Qv = d.Qv ∧ N ∣ d'.level := by
  obtain ⟨m, hmN, hcop, hdvd⟩ := exists_strip d.Qv hN
  exact ⟨⟨d.Qv, N, m, d.adm, Nat.pos_of_ne_zero hN, ne_zero_of_dvd_ne_zero hN hmN, hcop⟩, rfl,
    hdvd N le_rfl⟩

variable {Cx : Ctx Z} {l : ℕ} [Fact l.Prime]

/-- Move the data of a place to another datum. -/
def ASite.shift {S : Site Cx} (D : ASite S l) (d : Datum Z) (hv : S.v ∈ d.Qv) :
    ASite (Cx := Cx) ⟨d, S.v, hv, S.M⟩ l := ⟨D.y, D.b, D.seed, D.a, D.a_pos, D.n, D.ha, D.hout, D.hext, D.hp⟩

theorem exists_mov (S : Site Cx) (hZ : ¬ Cx.X.InZ (layer (extOf Cx) l) S.v) :
    ∃ g, ∃ y, ρA Cx l (S.inc g) y ≠ y := by
  by_contra h
  push Not at h
  refine hZ ⟨(S.d.adm _ S.hv).2, fun g => exists_lift_centralizing (X := extOf Cx) (l := l)
    fun y => ?_⟩
  have := h (S.e g) y
  change ρA Cx l (Cx.X.incl S.v (S.e.symm (S.e g))) y = y at this
  rwa [MulEquiv.symm_apply_apply] at this

theorem false_of_char {y : Ch Cx l} {c : (extOf Cx).C} (hc : y.1 c ≠ 0) : False := by
  have hl : l.Prime := Fact.out
  have hN : Cx.X.IsLayer (layer (extOf Cx) l) := isLayer
  have hnc : ¬ Cx.X.Central (layer (extOf Cx) l) := fun h =>
    hc ((mem_layer (X := extOf Cx) (l := l) (c := c)).1 ((Cx.nocentral Cx.X _ hN h).ge c.2) y)
  obtain ⟨m, -, hsup⟩ := Cx.supply
  obtain ⟨d₀, hcard, hd₀, -, hQ⟩ := exists_datum (Cx.moving Cx.X _ hN hnc) (fun v hv => hv.1) ∅
    hl.ne_zero m 1
  have hsite : ∀ v : d₀.Qv, Nonempty (ASite (Cx.site d₀ v.2) l) := fun v => by
    have hp : (v.1.prime : ZMod l) ≠ 0 := fun h =>
      d₀.coprime v v.2 (by
        rw [hd₀, (Nat.prime_dvd_prime_iff_eq hl (prime_prime _)).1
          ((ZMod.natCast_eq_zero_iff _ _).1 h)])
    exact exists_asite _ hp (exists_mov _ (hQ v v.2).1.2)
  let D := fun v => (hsite v).some
  let N := ∏ v : d₀.Qv, (D v).n.1
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => (D v).n.2
  obtain ⟨d, hd, hdvd⟩ := exists_datum_dvd d₀ hN0
  refine false_of_windows (hsup d (hd ▸ hcard)) fun v hv => ?_
  let w : d₀.Qv := ⟨v, hd ▸ hv⟩
  exact ((D w).shift d hv).windows ((Finset.dvd_prod_of_mem _ (Finset.mem_univ w)).trans hdvd)

/-- **Exclusion of abelian layers.** -/
theorem abelian : Contract.Abelian := fun _ h X => by
  by_contra hC
  obtain ⟨l, hl, y, c, hc⟩ := exists_char (X := extOf (Ctx.mk' h X)) hC
  have := Fact.mk hl
  exact false_of_char (Cx := Ctx.mk' h X) hc

end

end LayerPart.AB
