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

public import QuaternionKernel.Ham.Abelian2.Extend
public import QuaternionKernel.Ham.Abelian2.Family

/-!
# Extension over a product of two factors

`P = Q B`, where `Q` and `B` commute modulo `C`. In the application `Q`
is the preimage of the part of `K(lev)` supported on `Qv` and `B` the preimage of the part
supported outside `Qv`. `M ≤ Q` has finite index prime to `l` in `Q`.
-/

@[expose] public section

namespace Ham.Abelian2

open Subgroup

variable {G : Type*} [Group G] {l : ℕ}

/-- A finite quotient of exponent prime to `l` has order prime to `l`. -/
theorem coprime_relIndex_of_pow_mem [Fact l.Prime] {D P : Subgroup G} (hN : Normalizes P D)
    (hfin : D.relIndex P ≠ 0) (hpow : ∀ x ∈ P, ∃ n : ℕ, n.Coprime l ∧ x ^ n ∈ D) :
    (D.relIndex P).Coprime l := by
  let D' : Subgroup P := D.subgroupOf P
  have : D'.Normal := ⟨fun d hd x => hN x x.2 d hd⟩
  have : D'.FiniteIndex := ⟨hfin⟩
  refine ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hdvd => ?_).symm
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ D') l hdvd
  induction q using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨n, hn, hx⟩ := hpow x x.2
    have : (x : P ⧸ D') ^ n = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hx
    have := orderOf_dvd_of_pow_eq_one this
    rw [hq] at this
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hn.symm this

/-- `P = Q B` with `Q` and `B` commuting modulo `C`, and `M ≤ Q` of index prime to `l`. -/
structure Decomp (l : ℕ) (C B Q M P : Subgroup G) : Prop where
  le_C : C ≤ B
  le_B : B ≤ P
  le_Q : Q ≤ P
  le_M : M ≤ Q
  norm_B : Normalizes P B
  norm_M : Normalizes P M
  decomp : ∀ x ∈ P, ∃ q ∈ Q, ∃ b ∈ B, q * b = x
  comm_mem : ∀ q ∈ Q, ∀ b ∈ B, comm q b ∈ C
  finite : (M ⊔ B).relIndex P ≠ 0
  coprime : ∀ q ∈ Q, ∃ n : ℕ, n.Coprime l ∧ q ^ n ∈ M ⊔ B

namespace Decomp

variable {C B Q M P : Subgroup G} (D : Decomp l C B Q M P)

include D

theorem norm_MB : Normalizes M B := fun x hx => D.norm_B x (D.le_Q (D.le_M hx))

theorem prod_eq : prodSub M B D.norm_MB = M ⊔ B :=
  le_antisymm (prodSub_le _ le_sup_left le_sup_right)
    (sup_le (left_le_prodSub _) (right_le_prodSub _))

theorem norm_sup : Normalizes P (M ⊔ B) := by
  rw [← D.prod_eq]
  rintro x hx _ ⟨m, hm, b, hb, rfl⟩
  exact ⟨_, D.norm_M x hx m hm, _, D.norm_B x hx b hb, by group⟩

theorem exists_pow {x : G} (hx : x ∈ P) : ∃ n : ℕ, n.Coprime l ∧ x ^ n ∈ M ⊔ B := by
  obtain ⟨q, hq, b, hb, rfl⟩ := D.decomp x hx
  obtain ⟨n, hn, hqn⟩ := D.coprime q hq
  have key : ∀ n : ℕ, ∃ b' ∈ B, (q * b) ^ n = q ^ n * b' := fun n => by
    induction n with
    | zero => exact ⟨1, B.one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨b', hb', e⟩ := ih
      exact ⟨_, B.mul_mem (D.norm_B.inv (D.le_Q hq) hb') hb, by
        rw [pow_succ, pow_succ, e]; group⟩
  obtain ⟨b', hb', e⟩ := key n
  exact ⟨n, hn, e ▸ mul_mem hqn (mem_sup_right hb')⟩

variable {f : G → ZMod l}

/-- The character `q ↦ f [q, b]` of `Q`. -/
theorem isChar_comm (hf : IsChar B f) (hfix : ∀ x ∈ P, ∀ c ∈ C, f (x * c * x⁻¹) = f c)
    {b : G} (hb : b ∈ B) : IsChar Q fun x => f (comm x b) := by
  intro x hx y hy
  have h1 := D.comm_mem x hx b hb
  have h2 := D.comm_mem y hy b hb
  have h3 : x * comm y b * x⁻¹ ∈ B := D.norm_B x (D.le_Q hx) _ (D.le_C h2)
  dsimp only
  rw [show comm (x * y) b = x * comm y b * x⁻¹ * comm x b by unfold comm; group,
    hf _ h3 _ (D.le_C h1), hfix x (D.le_Q hx) _ h2, add_comm]

/-- `Q` fixes `f` on `B`. -/
theorem comm_eq_zero [Fact l.Prime] (hf : IsChar B f)
    (hfix : ∀ x ∈ P, ∀ c ∈ C, f (x * c * x⁻¹) = f c) (hM : ∀ m ∈ M, m ∈ B → f m = 0)
    {q b : G} (hq : q ∈ Q) (hb : b ∈ B) : f (comm q b) = 0 := by
  obtain ⟨n, hn, hqn⟩ := D.coprime q hq
  rw [← D.prod_eq] at hqn
  obtain ⟨m, hm, c, hcB, he⟩ := hqn
  have hcQ : c ∈ Q := by
    have := Q.mul_mem (Q.inv_mem (D.le_M hm)) (Q.pow_mem hq n)
    rwa [← he, inv_mul_cancel_left] at this
  have hg := D.isChar_comm hf hfix hb
  have h1 : f (comm m b) = 0 := by
    refine hM _ ?_ (D.le_C (D.comm_mem m (D.le_M hm) b hb))
    have := M.mul_mem hm (D.norm_M b (D.le_B hb) _ (M.inv_mem hm))
    rwa [show m * (b * m⁻¹ * b⁻¹) = comm m b by unfold comm; group] at this
  have h2 : f (comm c b) = 0 := by
    rw [comm, hf _ (B.mul_mem (B.mul_mem hcB hb) (B.inv_mem hcB)) _ (B.inv_mem hb),
      hf.conj hcB hb, hf.inv hb, add_neg_cancel]
  have h0 : f (comm (q ^ n) b) = 0 := by
    rw [← he]
    exact (hg m (D.le_M hm) c hcQ).trans (by simp [h1, h2])
  have := hg.pow hq n
  simp only [h0] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (cast_ne_zero_of_coprime hn)

/-- **The splitting step.** A character of `B`, fixed by `P` on `C` and vanishing on
`M ∩ B`, extends to a character of `P` vanishing on `M`. -/
theorem exists_extend [Fact l.Prime] (hf : IsChar B f)
    (hfix : ∀ x ∈ P, ∀ c ∈ C, f (x * c * x⁻¹) = f c) (hM : ∀ m ∈ M, m ∈ B → f m = 0) :
    ∃ F : G → ZMod l, IsChar P F ∧ (∀ b ∈ B, F b = f b) ∧ ∀ m ∈ M, F m = 0 := by
  refine exists_extend_prod D.le_B (D.le_M.trans D.le_Q) D.norm_B D.norm_M hf hM
    (D.prod_eq ▸ coprime_relIndex_of_pow_mem D.norm_sup D.finite fun x hx => D.exists_pow hx)
    fun {x b} hx hb => ?_
  obtain ⟨q, hq, b', hb', rfl⟩ := D.decomp x hx
  have hc : b' * b * b'⁻¹ ∈ B := B.mul_mem (B.mul_mem hb' hb) (B.inv_mem hb')
  have := D.comm_eq_zero hf hfix hM hq hc
  rw [comm, hf _ (D.norm_B q (D.le_Q hq) _ hc) _ (B.inv_mem hc), hf.inv hc,
    add_neg_eq_zero] at this
  rw [show q * b' * b * (q * b')⁻¹ = q * (b' * b * b'⁻¹) * q⁻¹ by group, this, hf.conj hb' hb]

end Decomp

/-- `ι` approximates every element of `C` modulo `O` by an element of `H`. -/
def Approx {Γ : Type*} [Group Γ] (ι : Γ →* G) (H : Subgroup Γ) (C O : Subgroup G) : Prop :=
  ∀ c ∈ C, ∃ t ∈ H, c⁻¹ * ι t ∈ O

/-- Characters of `P` vanishing on `O`, whose differences under `ι s` are jointly
surjective on `C`, make `s` wide for `H`. -/
theorem wide_of_extend {Γ : Type*} [Group Γ] {C O P : Subgroup G} (ι : Γ →* G)
    {H : Subgroup Γ} (hH : ∀ t ∈ H, ι t ∈ P) (hCP : C ≤ P) (hOP : O ≤ P)
    (hden : Approx ι H C O) {s : Γ}
    (hsP : ∀ x ∈ P, ι s * x * (ι s)⁻¹ ∈ P) (hsO : ∀ x ∈ O, ι s * x * (ι s)⁻¹ ∈ O)
    {k : ℕ} {F : Fin k → G → ZMod l} (hF : ∀ i, IsChar P (F i))
    (hFO : ∀ i, ∀ o ∈ O, F i o = 0)
    (hon : JointlyOnto C fun i c => F i (ι s * c * (ι s)⁻¹) - F i c) : Wide l H k s := by
  refine ⟨fun i t => F i (ι t), fun i x hx y hy => ?_, fun v => ?_⟩
  · simp only [map_mul]; exact hF i _ (hH x hx) _ (hH y hy)
  obtain ⟨c, hc, hv⟩ := hon v
  obtain ⟨t, ht, ho⟩ := hden c hc
  refine ⟨t, ht, fun i => ?_⟩
  have hcP := hCP hc
  have hoP := hOP ho
  have htP := hH t ht
  have e1 : F i (ι t) = F i c := by
    rw [show ι t = c * (c⁻¹ * ι t) by group, hF i _ hcP _ hoP, hFO i _ ho, add_zero]
  have e2 : F i (ι s * ι t * (ι s)⁻¹) = F i (ι s * c * (ι s)⁻¹) := by
    rw [show ι s * ι t * (ι s)⁻¹ = ι s * c * (ι s)⁻¹ * (ι s * (c⁻¹ * ι t) * (ι s)⁻¹) by group,
      hF i _ (hsP c hcP) _ (hsP _ hoP), hFO i _ (hsO _ ho), add_zero]
  rw [← hv i]
  change F i (ι (comm s t)) = F i (ι s * c * (ι s)⁻¹) - F i c
  rw [show ι (comm s t) = comm (ι s) (ι t) by simp [comm], comm,
    hF i _ (hsP _ htP) _ (P.inv_mem htP), (hF i).inv htP, e1, e2, sub_eq_add_neg]

end Ham.Abelian2
