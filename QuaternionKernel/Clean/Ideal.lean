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

public import QuaternionKernel.Clean.Engine
public import QuaternionKernel.Iface.Count
public import QuaternionKernel.Boxes.Extra

/-!
# The arithmetic of nonzero ideals of a number field
-/

@[expose] public section

namespace QuaternionKernel.Clean

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors
set_option linter.unusedSectionVars false

variable (K : Type) [Field K] [NumberField K]

/-- Nonzero ideals. -/
abbrev Idl : Type := (Ideal (𝓞 K))⁰

variable {K}

namespace Idl

lemma ne (a : Idl K) : (a : Ideal (𝓞 K)) ≠ 0 := nonZeroDivisors.coe_ne_zero a

/-- Bundle a nonzero ideal. -/
def mk (a : Ideal (𝓞 K)) (ha : a ≠ 0) : Idl K := ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩

@[simp] lemma coe_mk (a : Ideal (𝓞 K)) (ha : a ≠ 0) : (mk a ha : Ideal (𝓞 K)) = a := rfl

/-- Bundle an ideal, replacing zero by one. -/
def of (a : Ideal (𝓞 K)) : Idl K := if h : a = 0 then 1 else mk a h

lemma coe_of {a : Ideal (𝓞 K)} (ha : a ≠ 0) : (of a : Ideal (𝓞 K)) = a := by
  rw [of, dite_eq_right ha]; rfl

lemma dvd_iff {a b : Idl K} : a ∣ b ↔ (a : Ideal (𝓞 K)) ∣ b := nonZeroDivisors_dvd_iff_dvd_coe

lemma coe_ne_one {a : Idl K} (h : a ≠ 1) : (a : Ideal (𝓞 K)) ≠ 1 := fun e => h (Subtype.ext e)

end Idl

lemma exists_prime_dvd {n : Ideal (𝓞 K)} (h0 : n ≠ 0) (h1 : n ≠ 1) : ∃ q, Prime q ∧ q ∣ n :=
  WfDvdMonoid.exists_irreducible_factor (mt isUnit_iff_eq_one.1 h1) h0 |>.imp fun _ h =>
    ⟨h.1.prime, h.2⟩

lemma dvd_of_dvd_mul_of_disj {a b c : Ideal (𝓞 K)} (ha : a ≠ 0)
    (h : ∀ q, Prime q → q ∣ a → ¬ q ∣ b) (hd : a ∣ b * c) : a ∣ c :=
  UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors ha
    (fun h1 h2 hq => h _ hq h1 h2) hd

lemma sq_dvd_mul {p a b : Ideal (𝓞 K)} (hp : Prime p) (h : p * p ∣ a * b) :
    p * p ∣ a ∨ p * p ∣ b ∨ (p ∣ a ∧ p ∣ b) := by
  rw [← sq] at h ⊢
  by_cases ha : p ∣ a
  · by_cases hb : p ∣ b
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inl (hp.pow_dvd_of_dvd_mul_right _ hb h)
  · exact Or.inr (Or.inl (hp.pow_dvd_of_dvd_mul_left _ ha h))

variable (K) in
/-- The arithmetic of nonzero ideals of `K`. -/
def arith : Arith (Idl K) where
  N a := absNorm (a : Ideal (𝓞 K))
  N_pos a := Nat.pos_of_ne_zero fun h => Idl.ne a (absNorm_eq_zero_iff.1 h)
  N_mul a b := map_mul absNorm (a : Ideal (𝓞 K)) b
  eq_one a h := Subtype.ext ((absNorm_eq_one_iff.1 h).trans one_eq_top.symm)
  below n := {a ∈ (Ring.HasFiniteQuotients.finite_absNorm_le₀ (S := 𝓞 K) n).toFinset |
    absNorm (a : Ideal (𝓞 K)) < n}
  mem_below n a := by
    simp only [mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    exact le_of_lt
  IsP p := Prime (p : Ideal (𝓞 K))
  p_dvd p a b hp h := by
    simp only [Idl.dvd_iff, Submonoid.coe_mul] at h ⊢; exact hp.dvd_or_dvd h
  p_ne p hp h := hp.not_dvd_one (by rw [h]; exact dvd_rfl)
  exists_p a ha := by
    obtain ⟨q, hq, hd⟩ := exists_prime_dvd (Idl.ne a) (Idl.coe_ne_one ha)
    exact ⟨Idl.mk q hq.ne_zero, hq, Idl.dvd_iff.2 hd⟩
  split e a b h := by
    rw [Idl.dvd_iff, Submonoid.coe_mul] at h
    obtain ⟨x, y, hx, hy, he⟩ := exists_dvd_and_dvd_of_dvd_mul h
    exact ⟨Idl.mk x (ne_zero_of_dvd_ne_zero (Idl.ne a) hx),
      Idl.mk y (ne_zero_of_dvd_ne_zero (Idl.ne b) hy), Idl.dvd_iff.2 hx, Idl.dvd_iff.2 hy,
      Subtype.ext he⟩
  sq_mul p a b hp h := by
    simp only [Idl.dvd_iff, Submonoid.coe_mul] at h ⊢; exact sq_dvd_mul hp h

lemma arith_N (a : Idl K) : (arith K).N a = absNorm (a : Ideal (𝓞 K)) := rfl

lemma squarefree_of_sqf {a : Idl K} (h : (arith K).Sqf a) : Squarefree (a : Ideal (𝓞 K)) :=
  (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero (Idl.ne a)).2 fun x hx hd =>
    h (Idl.mk x hx.ne_zero) hx.prime (Idl.dvd_iff.2 hd)

lemma rough_iff {w : ℕ} {a : Idl K} : (arith K).Rough w a ↔ RoughIdl w (a : Ideal (𝓞 K)) := by
  refine ⟨fun h => ⟨Idl.ne a, fun q hq hd => ?_⟩, fun h p hp hd => ?_⟩
  · have := h (Idl.mk q hq.ne_zero) hq (Idl.dvd_iff.2 hd)
    unfold absNm; exact_mod_cast this
  · have := h.2 p hp (Idl.dvd_iff.1 hd)
    unfold absNm at this; exact_mod_cast this

/-- Forget the bundling. -/
def unb (F : Finset (Idl K)) : Finset (Ideal (𝓞 K)) := F.map (Function.Embedding.subtype _)

lemma mem_unb {F : Finset (Idl K)} {n : Ideal (𝓞 K)} : n ∈ unb F ↔ ∃ a ∈ F, (a : Ideal _) = n :=
  mem_map

lemma rsum_unb (F : Finset (Idl K)) : recSum (unb F) = (arith K).rsum F := by
  rw [unb, recSum, sum_map]; rfl

/-! ### Coprimality -/

/-- No prime divides both. -/
def Disj (a b : Ideal (𝓞 K)) : Prop := ∀ q, Prime q → q ∣ a → ¬ q ∣ b

lemma Disj.symm {a b : Ideal (𝓞 K)} (h : Disj a b) : Disj b a := fun q hq h1 h2 => h q hq h2 h1

lemma Disj.left {a a' b : Ideal (𝓞 K)} (h : Disj a b) (ha : a' ∣ a) : Disj a' b :=
  fun q hq h1 => h q hq (h1.trans ha)

lemma Disj.right {a b b' : Ideal (𝓞 K)} (h : Disj a b) (hb : b' ∣ b) : Disj a b' :=
  fun q hq h1 h2 => h q hq h1 (h2.trans hb)

lemma Disj.mul {a a' b : Ideal (𝓞 K)} (h : Disj a b) (h' : Disj a' b) : Disj (a * a') b :=
  fun q hq hd => (hq.dvd_or_dvd hd).elim (h q hq) (h' q hq)

lemma disj_one (b : Ideal (𝓞 K)) : Disj 1 b := fun _ hq hd => absurd hd hq.not_dvd_one

lemma Disj.coprime {a b : Ideal (𝓞 K)} (ha : a ≠ 0) (h : Disj a b) : IsCoprime a b := by
  rw [isCoprime_iff_sup_eq]
  by_contra hne
  have h0 : a ⊔ b ≠ 0 := fun e => ha (le_bot_iff.1 ((sup_le_iff.1 e.le).1))
  obtain ⟨q, hq, hd⟩ := exists_prime_dvd h0 (fun e => hne (e.trans one_eq_top))
  exact h q hq (hd.trans (dvd_iff_le.2 le_sup_left)) (hd.trans (dvd_iff_le.2 le_sup_right))

lemma dvd_span {a : Ideal (𝓞 K)} {x : 𝓞 K} : a ∣ span {x} ↔ x ∈ a := by
  rw [dvd_iff_le, span_singleton_le_iff_mem]

lemma disj_span {a : Ideal (𝓞 K)} {x : 𝓞 K} : Disj a (span {x}) ↔ ∀ q, Prime q → q ∣ a → x ∉ q :=
  by simp only [Disj, dvd_span]

/-- A detector on the ideals prime to `M`. -/
def mkDet {G : Type} [AddCommGroup G] (M : Ideal (𝓞 K)) (det : Ideal (𝓞 K) → G)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → Disj a M → Disj b M → det (a * b) = det a + det b)
    (two : ∀ x : G, x + x = 0) : Det (Idl K) G where
  ok a := Disj a M
  ok_dvd _ _ h hd := h.left (Idl.dvd_iff.1 hd)
  ok_mul _ _ h h' := h.mul h'
  cls a := det a
  cls_mul a b h h' := hmul a b (Idl.ne a) (Idl.ne b) h h'
  two := two

end

end QuaternionKernel.Clean
