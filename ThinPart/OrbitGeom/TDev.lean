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

public import ThinPart.OrbitGeom.TAvg

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G D ι : Type} [Group G] [Fintype G] [AddCommGroup D] [Fintype ι]

/-- A nontrivial `p`-group has a normal subgroup of index `p`. -/
theorem exists_step {p : ℕ} [hp : Fact p.Prime] {H : Subgroup G} (hH : IsPGroup p H)
    (hne : H ≠ ⊥) : ∃ K σ, Step K H σ p := by
  obtain ⟨n, hn⟩ := hH.exists_card_eq
  obtain _ | n := n
  · exact absurd (Subgroup.card_eq_one.1 hn) hne
  obtain ⟨K, hK, hle⟩ := Sylow.exists_subgroup_card_pow_prime_le hp.out H (n := n)
    (hn ▸ pow_dvd_pow p n.le_succ)
  have c1 : Nat.card H = p * Nat.card K := by rw [hn, hK, pow_succ']
  have c2 : Nat.card (K.subgroupOf H) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have c3 : (K.subgroupOf H).index = p := by
    have := (K.subgroupOf H).index_mul_card
    rw [c2, c1] at this
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos this
  have : (K.subgroupOf H).Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [c3, hn, hp.out.pow_minFac n.succ_ne_zero])
  have c4 : Nat.card (H ⧸ K.subgroupOf H) = p := c3
  have : Fact (Nat.card (H ⧸ K.subgroupOf H)).Prime := ⟨c4 ▸ hp.out⟩
  have : Nontrivial (H ⧸ K.subgroupOf H) := Finite.one_lt_card_iff_nontrivial.1
    (c4 ▸ hp.out.one_lt)
  obtain ⟨q, hq⟩ := exists_ne (1 : H ⧸ K.subgroupOf H)
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨K, σ, hle, σ.2, hp.out.pos, fun k hk => ?_, ?_, fun h hh => ?_, c1⟩
  · exact ‹(K.subgroupOf H).Normal›.conj_mem' ⟨k, hle hk⟩ hk σ
  · have : σ ^ p ∈ K.subgroupOf H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← c4, pow_card_eq_one']
    exact this
  · have := mem_powers_iff_mem_zpowers.2 (mem_zpowers_of_prime_card c4 hq (g' := ((⟨h, hh⟩ : H) : H ⧸ K.subgroupOf H)))
    rw [mem_powers_iff_mem_range_orderOf, orderOf_eq_prime (c4 ▸ pow_card_eq_one') hq] at this
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 this
    have hi := Finset.mem_range.1 hi
    refine ⟨i, hi, ?_⟩
    have : (σ ^ i)⁻¹ * ⟨h, hh⟩ ∈ K.subgroupOf H := QuotientGroup.eq.1 e
    exact this

/-- Elements fixed by `H` modulo `B`. -/
def Act.fixQ (a : Act G D) (H : Subgroup G) (B : AddSubgroup D) : AddSubgroup D where
  carrier := {x | ∀ g ∈ H, a g x - x ∈ B}
  add_mem' hx hy g hg := by rw [map_add, add_sub_add_comm]; exact add_mem (hx g hg) (hy g hg)
  zero_mem' g _ := by simp
  neg_mem' hx g hg := by rw [map_neg, neg_sub_neg, ← neg_sub]; exact neg_mem (hx g hg)

theorem fixQ_le (a : Act G D) (H : Subgroup G) (B : AddSubgroup D) : a.fix H ≤ a.fixQ H B :=
  fun x hx g hg => by rw [hx g hg, sub_self]; exact zero_mem _

/-- Data for the cyclic dévissage. -/
structure Dev (G ι : Type) [Group G] [Fintype G] where
  B : AddSubgroup (ι → G → ℤ)
  P : Subgroup G → AddSubgroup (ι → G → ℤ)
  γ : ℕ
  γ_pos : 0 < γ
  stab : (fact G ι).Stable B
  fin : B.index ≠ 0
  P_le : ∀ H, P H ≤ B ⊓ (fact G ι).fix H
  P_bot : B ≤ P ⊥
  nrm_le : ∀ K, B.map ((fact G ι).nrm K) ≤ P K
  P_stab : ∀ K H σ p, Step K H σ p → ∀ x ∈ P K, fact G ι σ x ∈ P K
  amb : ∀ K H σ p, Step K H σ p → p.Prime → IdxLe ((fact G ι).fix H ⊔ P K)
    ((fact G ι).fix K ⊓ (P K).comap (dif ((fact G ι).op σ))) γ
  gen : ∀ K H σ p, Step K H σ p → p.Prime →
    IdxLe (((fact G ι).fix K).map (cn ((fact G ι).op σ) p) ⊔ P K) ((fact G ι).fix H) γ

theorem IdxLe.up_inf {T S U : AddSubgroup D} {n : ℕ} (h : IdxLe T S n) (hU : T ⊓ S ≤ U) :
    IdxLe U S n := IdxLe.up (T := T ⊓ S) (by rwa [IdxLe, inf_relIndex_right]) hU

namespace Dev
variable (V : Dev G ι)

/-- The bound after climbing to a group of order `m`. -/
def bd (m : ℕ) : ℕ := (V.γ ^ 2) ^ (3 ^ m)

theorem bd_pos (m : ℕ) : 0 < V.bd m := pow_pos (pow_pos V.γ_pos _) _

theorem bd_step {m m' : ℕ} (h : m < m') : V.bd m * V.bd m * V.γ ^ 2 ≤ V.bd m' := by
  rw [bd, bd, ← pow_add, ← pow_succ]
  refine Nat.pow_le_pow_right (pow_pos V.γ_pos _) ?_
  have h1 : 3 ^ m * 3 ≤ 3 ^ m' := Nat.pow_le_pow_right three_pos h
  have h2 : 0 < 3 ^ m := pow_pos three_pos _
  generalize 3 ^ m = u at *
  generalize 3 ^ m' = v at *
  omega

theorem nrm_bot (x : D) (a : Act G D) : a.nrm ⊥ x = x := by
  rw [a.nrm_of_mem fun g hg => by rw [Subgroup.mem_bot.1 hg, a.one_app], Subgroup.card_bot, one_smul]

theorem fix_bot (a : Act G D) : a.fix ⊥ = ⊤ :=
  eq_top_iff.2 fun x _ g hg => by rw [Subgroup.mem_bot.1 hg, a.one_app]

/-- **Dévissage.** Bounds for `[B^H : N_H B]` and `[(D/B)^H : D^H B/B]` on `p`-groups. -/
theorem bound {p : ℕ} [hp : Fact p.Prime] (m : ℕ) : ∀ H : Subgroup G, Nat.card H = m →
    IsPGroup p H →
    IdxLe (V.B.map ((fact G ι).nrm H)) (V.B ⊓ (fact G ι).fix H) (V.bd m) ∧
    IdxLe ((fact G ι).fix H ⊔ V.B) ((fact G ι).fixQ H V.B) (V.bd m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro H hm hH
  by_cases hne : H = ⊥
  · subst hne
    rw [fix_bot]
    exact ⟨.of_le (fun x hx => ⟨x, hx.1, nrm_bot x _⟩) (V.bd_pos m),
      .of_le (le_sup_of_le_left le_top) (V.bd_pos m)⟩
  obtain ⟨K, σ, S⟩ := exists_step hH hne
  have hlt : Nat.card K < m := by
    rw [← hm, S.card]; exact lt_mul_of_one_lt_left Nat.card_pos hp.out.one_lt
  obtain ⟨α, β⟩ := ih _ hlt K rfl (hH.to_le S.le)
  set a := fact G ι
  have hPK : V.P K ≤ a.fix K := le_trans (V.P_le K) inf_le_right
  have hPB : V.P K ≤ V.B := le_trans (V.P_le K) inf_le_left
  have α' := α.up (V.nrm_le K)
  have hfin : (V.P K).relIndex (a.fix K) ≠ 0 := relIndex_ne_zero_trans α'.1 fun h =>
    V.fin (index_eq_zero_of_relIndex_eq_zero (inf_relIndex_right V.B (a.fix K) ▸ h))
  have C := S.cyc hPK hfin (V.P_stab K H σ p S)
  have amb := V.amb K H σ p S hp.out
  rw [S.fix_eq] at amb
  have gen := V.gen K H σ p S hp.out
  rw [S.fix_eq] at gen
  have τ := C.tate_le amb gen
  rw [← sq] at τ
  have hB : V.P K ⊓ fx (a.op σ) = V.P K ⊓ a.fix H := by
    rw [S.fix_eq, ← inf_assoc, inf_eq_left.2 hPK]
  constructor
  · refine IdxLe.mono ?_ (V.bd_step hlt)
    have e : V.B.map (a.nrm H) = (V.B.map (a.nrm K)).map (cn (a.op σ) p) := by
      rw [map_map]; congr 1; exact AddMonoidHom.ext (S.nrm_eq a)
    rw [e, mul_right_comm]
    have t1 := (IdxLe.map (cn (a.op σ) p) (α.down (V.P_le K))).trans τ
    refine t1.trans ?_
    rw [hB]
    exact (α'.down (inf_le_inf_left _ (a.fix_anti S.le))).up_inf fun x hx => ⟨hx.1, hx.2.2⟩
  · refine IdxLe.mono ?_ (V.bd_step hlt)
    have hd : ∀ x ∈ a.fix K ⊓ a.fixQ H V.B, dif (a.op σ) x ∈ V.B ⊓ a.fix K := fun x hx =>
      ⟨hx.2 σ S.mem, (a.fix K).sub_mem (C.sA x hx.1) hx.1⟩
    have t1 : IdxLe (a.fix K ⊓ (V.P K).comap (dif (a.op σ))) (a.fix K ⊓ a.fixQ H V.B)
        (V.bd (Nat.card K)) :=
      ((α'.comap (dif (a.op σ))).down (U := a.fix K ⊓ a.fixQ H V.B) hd).up_inf fun x hx => ⟨hx.2.1, hx.1⟩
    rw [← S.fix_eq] at amb
    have t2 := ((amb.mono (Nat.le_self_pow two_ne_zero _)).trans t1).up
      (sup_le_sup_left hPB (a.fix H))
    have hle : a.fixQ H V.B ≤ a.fixQ K V.B := fun x hx g hg => hx g (S.le hg)
    have t3 : IdxLe ((a.fix K ⊓ a.fixQ H V.B) ⊔ (a.fix H ⊔ V.B)) (a.fixQ H V.B)
        (V.bd (Nat.card K)) := by
      refine (β.down hle).up_inf fun x hx => ?_
      obtain ⟨y, hy, z, hz, e⟩ := mem_sup.1 hx.1
      have hz' : z ∈ a.fixQ H V.B := fun g _ => sub_mem (V.stab g z hz) hz
      have hy' : y ∈ a.fixQ H V.B := by simpa [← e] using sub_mem (show x ∈ a.fixQ H V.B from hx.2) hz'
      exact e ▸ add_mem (mem_sup_left ⟨hy, hy'⟩) (mem_sup_right (mem_sup_right hz))
    rw [mul_comm, ← mul_assoc]
    exact (show IdxLe _ _ _ by unfold IdxLe; rw [idx_sup_of_le' le_rfl]; exact t2).trans t3

end Dev

end

end OrbitGeom.Tor
