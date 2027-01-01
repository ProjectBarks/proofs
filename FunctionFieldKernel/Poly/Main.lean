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

public import FunctionFieldKernel.Poly.Fam

/-!
# Proposition 10 over `F[T]`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace Polys

open Finset Real Polynomial CleanPairs Mon
open scoped Finset Classical

noncomputable section

variable {F : Type} [Field F] [Finite F]

/-- A detector: a homomorphism from the monic polynomials prime to `W` to a group of exponent
two, determined on each degree by the residue modulo `V`. -/
structure Detector (F G : Type) [Field F] [AddCommGroup G] where
  /-- The modulus. -/
  V : F[X]
  /-- The excluded primes are those dividing `W`. -/
  W : F[X]
  V_ne : V ≠ 0
  W_ne : W ≠ 0
  supp : ∀ p : F[X], Irreducible p → p ∣ V → p ∣ W
  det : F[X] → G
  mul : ∀ a b : F[X], a.Monic → b.Monic → IsCoprime a W → IsCoprime b W → det (a * b) = det a + det b
  two : ∀ x : G, x + x = 0
  congr : ∀ a b : F[X], a.Monic → b.Monic → IsCoprime a W → IsCoprime b W →
    a.natDegree = b.natDegree → V ∣ a - b → det a = det b

/-- `f` is clean for the pair `(z, h)`. -/
def Clean {G : Type} [Zero G] (det : F[X] → G) (z h : F[X]) : Prop :=
  ∀ e : F[X], e.Monic → e ∣ z * h → det e = 0 → e = 1 ∨ e = z ∨ e = h ∨ e = z * h

namespace Detector

variable {G : Type} [AddCommGroup G] (D : Detector F G)

def Vm : Mon F := of D.V

lemma V_dvd_iff (x : F[X]) : (D.Vm : F[X]) ∣ x ↔ D.V ∣ x := (assoc D.V_ne).dvd_iff_dvd_left

lemma cop_res {V : Mon F} {a : F[X]} (h : IsCoprime a (V : F[X])) :
    a %ₘ (V : F[X]) ∈ units V := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨k, hk⟩ := res_dvd V a
  exact mem_filter.2 ⟨mem_low.2 (res_lt _ _), s, t - s * k, by linear_combination hst + s * hk⟩

lemma cop_V {a : F[X]} (h : IsCoprime a D.W) : IsCoprime a (D.Vm : F[X]) :=
  (cop_of fun p hp h1 h2 => Prime.not_isUnit hp (h.isUnit_of_dvd' h2
    (D.supp p hp.irr ((dvd_iff.1 h1).trans (assoc D.V_ne).dvd)))).symm

/-- The residues occupied by the class `x` in degree `d`. -/
def res (x : G) (d : ℕ) : Finset F[X] :=
  {r ∈ units D.Vm | ∃ a ∈ ofDeg (F := F) d, IsCoprime (a : F[X]) D.W ∧ D.det a = x ∧
    (a : F[X]) %ₘ (D.Vm : F[X]) = r}

lemma mem_res {a : Mon F} (ha : IsCoprime (a : F[X]) D.W) :
    (a : F[X]) %ₘ (D.Vm : F[X]) ∈ D.res (D.det a) a.deg :=
  mem_filter.2 ⟨cop_res (D.cop_V ha), a, mem_ofDeg.2 rfl, ha, rfl, rfl⟩

/-- Every class occupies at most a proportion `θ` of the residues prime to `V`. -/
def Thin (θ : ℝ) : Prop := ∀ x d, (#(D.res x d) : ℝ) ≤ θ * #(units D.Vm)

/-- A surjective detector that depends only on the residue modulo `V` is thin. -/
lemma thin_of_surj [Finite G]
    (hcong : ∀ a b : F[X], a.Monic → b.Monic → IsCoprime a D.W → IsCoprime b D.W →
      D.V ∣ a - b → D.det a = D.det b)
    (hs : ∀ x : G, ∃ c : F[X], c.Monic ∧ IsCoprime c D.W ∧ D.det c = x) :
    D.Thin (1 / Nat.card G) := by
  intro x d
  let := Fintype.ofFinite G
  choose c hc using hs
  have hG : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  rw [one_div_mul_eq_div, le_div_iff₀ hG, Nat.card_eq_fintype_card]
  have : #(D.res x d) * Fintype.card G ≤ #(units D.Vm) := by
    rw [← card_univ (α := G), ← card_product]
    refine card_le_card_of_injOn (fun q : F[X] × G => (q.1 * c q.2) %ₘ (D.Vm : F[X]))
      (fun q hq => ?_) ?_
    · have h1 := (mem_filter.1 (mem_filter.1 (mem_product.1 hq).1).1).2
      exact cop_res (h1.mul_left (D.cop_V (hc q.2).2.1))
    · rintro ⟨r, y⟩ h1 ⟨r', y'⟩ h2 h
      obtain ⟨a, ha, ca, rfl, rfl⟩ := (mem_filter.1 (mem_product.1 h1).1).2
      obtain ⟨b, hb, cb, eb, rfl⟩ := (mem_filter.1 (mem_product.1 h2).1).2
      simp only at h
      have k : ∀ (a : Mon F) (y : G), (D.Vm : F[X]) ∣
          (a : F[X]) * c y - ((a : F[X]) %ₘ (D.Vm : F[X]) * c y) %ₘ (D.Vm : F[X]) := fun a y => by
        convert dvd_neg.2 (dvd_add (res_dvd D.Vm ((a : F[X]) %ₘ (D.Vm : F[X]) * c y))
          (dvd_mul_of_dvd_left (res_dvd D.Vm a) (c y))) using 1
        ring
      have hd : (D.Vm : F[X]) ∣ (a : F[X]) * c y - b * c y' := by
        have := dvd_sub (k a y) (k b y')
        rwa [h, sub_sub_sub_cancel_right] at this
      have e := hcong _ _ (a.monic.mul (hc y).1) (b.monic.mul (hc y').1) (ca.mul_left (hc y).2.1)
        (cb.mul_left (hc y').2.1) ((D.V_dvd_iff _).1 hd)
      rw [D.mul _ _ a.monic (hc y).1 ca (hc y).2.1, D.mul _ _ b.monic (hc y').1 cb (hc y').2.1,
        eb, (hc y).2.2, (hc y').2.2] at e
      obtain rfl := add_left_cancel e
      congr 1
      refine modByMonic_eq_of_dvd_sub D.Vm.monic ?_
      refine (D.cop_V (hc y).2.1).symm.dvd_of_dvd_mul_right ?_
      convert hd using 1; ring
  exact_mod_cast this

/-- The abstract detector on polynomials prime to `M`. -/
def toDet (M : F[X]) (hM : ∀ p : F[X], Irreducible p → p ∣ D.W → p ∣ M) : Det (Mon F) G where
  ok a := IsCoprime (a : F[X]) M
  ok_dvd a b hb h := hb.of_isCoprime_of_dvd_left (dvd_iff.1 h)
  ok_mul a b ha hb := ha.mul_left hb
  cls a := D.det a
  cls_mul a b ha hb := D.mul _ _ a.monic b.monic
    (cop_of fun p hp h1 h2 => Fam.not_dvd_M hp ha (dvd_iff.1 h1) (hM p hp.irr h2))
    (cop_of fun p hp h1 h2 => Fam.not_dvd_M hp hb (dvd_iff.1 h1) (hM p hp.irr h2))
  two := D.two

end Detector

lemma cop_of_supp {a : Mon F} {M W : F[X]} (hM : ∀ p : F[X], Irreducible p → p ∣ W → p ∣ M)
    (ha : IsCoprime (a : F[X]) M) : IsCoprime (a : F[X]) W :=
  cop_of fun p hp h1 h2 => Fam.not_dvd_M hp ha (dvd_iff.1 h1) (hM p hp.irr h2)

lemma squarefree_of_sqf {a : Mon F} (h : (arith F).Sqf a) : Squarefree (a : F[X]) :=
  (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero a.ne).2 fun x hx hd => by
    have := assoc hx.ne_zero
    exact h (of x) (this.prime_iff.2 hx.prime) (dvd_iff.2 ((this.mul_mul this).dvd.trans hd))

lemma clean_of {G : Type} [Zero G] {det : F[X] → G} {z h : Mon F}
    (hc : IsClean (fun a : Mon F => det a) z h) : Clean det z h := fun e he hd h0 => by
  rcases hc (mk e he) (dvd_iff.2 hd) h0 with h | h | h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (Or.inl (congrArg Subtype.val h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))

/-- The norm of a polynomial as a real number. -/
def nrm (f : F[X]) : ℝ := (Nat.card F : ℝ) ^ f.natDegree

lemma N_le_nrm {a : Mon F} {f : F[X]} (hf : f ≠ 0) (h : (a : F[X]) ∣ f) : (a.N : ℝ) ≤ nrm f := by
  rw [N_cast]
  exact pow_le_pow_right₀ (by exact_mod_cast (by have := two_le_qq (F := F); omega : 1 ≤ qq F))
    (natDegree_le_of_dvd h hf)

/-- Hypotheses of Proposition 10 on one family. -/
structure Fam.Good {G : Type} [AddCommGroup G] (I : Fam F) (D : Detector F G) (η : ℝ) : Prop
    extends I.Hyp where
  le₁ : ∀ u ∈ low I.n, nrm (part I.M (I.f₁ u)) ≤ I.X ^ (1 + η)
  le₂ : ∀ u ∈ low I.n, nrm (part I.M (I.f₂ u)) ≤ I.X ^ (1 + η)
  det₁ : ∀ u ∈ low I.n, D.det (part I.M (I.f₁ u)) = 0
  det₂ : ∀ u ∈ low I.n, D.det (part I.M (I.f₂ u)) = 0

lemma Fam.Good.hyp {G : Type} [AddCommGroup G] {I : Fam F} {D : Detector F G} {η : ℝ}
    (H : I.Good D η) (hM : ∀ p : F[X], Irreducible p → p ∣ D.W → p ∣ I.M) {B : ℕ}
    (hB : ∀ n : ℕ, (n : ℝ) ≤ I.X ^ (1 + η) → n ≤ B) :
    I.fam.Hyp (arith F) (D.toDet I.M hM) B where
  z_le u hu := hB _ (by rw [arith_N, N_cast, deg, I.coe₁]; exact H.le₁ u hu)
  h_le u hu := hB _ (by rw [arith_N, N_cast, deg, I.coe₂]; exact H.le₂ u hu)
  ok_z u _ := I.cop₁ u
  ok_h u _ := I.cop₂ u
  cop u hu p hp h1 h2 := Prime.not_isUnit hp ((H.toHyp.cop u hu).isUnit_of_dvd' (dvd_iff.1 h1)
    (dvd_iff.1 h2))
  cls_z u hu := by change D.det _ = 0; rw [I.coe₁]; exact H.det₁ u hu
  cls_h u hu := by change D.det _ = 0; rw [I.coe₂]; exact H.det₂ u hu

variable (F) in
/-- **Proposition 10** for pairs of affine forms over `F[T]`. -/
theorem clean_fam : ∃ θ c₉ η : ℝ, 0 < θ ∧ 0 < c₉ ∧ 0 < η ∧
    ∀ {G : Type} [AddCommGroup G] (D : Detector F G) (θ' : ℝ) (M : F[X]), 0 ≤ θ' → θ' ≤ θ →
      D.Thin θ' → (∀ p : F[X], Irreducible p → p ∣ D.W → p ∣ M) →
    ∃ X₀ : ℝ, ∀ I : Fam F, I.M = M → X₀ ≤ I.X → I.Good D η →
      ∃ U ⊆ low I.n, c₉ * I.X / log I.X ^ 12 ≤ #U ∧ ∀ u ∈ U,
        Squarefree (part M (I.f₁ u) * part M (I.f₂ u)) ∧
          Clean D.det (part M (I.f₁ u)) (part M (I.f₂ u)) := by
  obtain ⟨κ, hκ1, hκ⟩ := exists_sieve (F := F)
  have hL := log_qq_pos (F := F)
  have hcB := cB_pos (F := F)
  let C : Consts := ⟨1, le_rfl, κ, hκ1, 12, cm F, cm_pos,
    max (2 * (1 + log (qq F)) ^ 12) (cB F), lt_max_of_lt_right hcB, 2, zero_le_two⟩
  have S : Sums C (arith F) := ⟨fun w Y S hw hwY hS => (sumA hw hwY S hS).trans (by
      have := one_le_log hw; have := one_le_log (hw.trans hwY)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun v w y Y S hv hvw hwy hyY hS => sumB hκ (le_max_right _ _) hv hvw hwy hyY S hS⟩
  obtain ⟨θ, c₉, η, hθ, hc₉, hη, hE⟩ := engine C cm_le_one S
  refine ⟨θ, c₉, η, hθ, hc₉, hη, fun {G} _ D θ' M h0 h1 hT hM => ?_⟩
  obtain ⟨X₀, hX₀⟩ := hE (D.toDet M hM) (cB F * (qq F : ℝ) ^ D.Vm.deg) isCoprime_one_left
    (by positivity) fun v w Y x S hv hvw hwY hS =>
      sumC hκ (le_max_right _ _) h0 h1 D.Vm (D.res x) (fun d => filter_subset _ _) (hT x)
        hv hvw hwY S fun a ha => by
          obtain ⟨k1, k2, k3, rfl, k5⟩ := hS a ha
          exact ⟨k1, k3, k5, D.mem_res (cop_of_supp hM k2)⟩
  refine ⟨X₀, ?_⟩
  rintro I rfl hX H
  refine ⟨I.fam.good (arith F) (D.toDet I.M hM), fun u hu => (Family.mem_good.1 hu).1,
    hX₀ I.fam I.V hX (fun B hB => H.hyp hM hB)
      (H.toHyp.sifted hκ rfl rfl le_rfl le_rfl fun _ h => h), fun u hu => ?_⟩
  obtain ⟨-, hs, hcl⟩ := Family.mem_good.1 hu
  have k1 := squarefree_of_sqf hs
  have k2 := clean_of (det := D.det) hcl
  rw [Submonoid.coe_mul, I.coe₁, I.coe₂] at k1
  rw [I.coe₁, I.coe₂] at k2
  exact ⟨k1, k2⟩

/-! ### The family `(z, A + c ^ 2 * z)` -/

/-- The family of pairs `(z, A + c² z)` for `z = z₀ + M u`, `deg u < n`. -/
def std (M A c z₀ : F[X]) (n : ℕ) : Fam F := ⟨M, z₀, M, A + c ^ 2 * z₀, c ^ 2 * M, n⟩

lemma std_f₂ (M A c z₀ : F[X]) (n : ℕ) (u : F[X]) :
    (std M A c z₀ n).f₂ u = A + c ^ 2 * (z₀ + M * u) := by
  simp only [std, Fam.f₂]; ring

lemma std_hyp {M A c z₀ : F[X]} {n : ℕ}
    (hsmall : ∀ p : F[X], Irreducible p → nrm p < 5 → p ∣ M)
    (hA : ∀ p : F[X], Irreducible p → p ∣ A → p ∣ M)
    (hne : ∀ u ∈ low n, z₀ + M * u ≠ 0 ∧ A + c ^ 2 * (z₀ + M * u) ≠ 0) :
    (std M A c z₀ n).Hyp where
  small p hp h := hsmall p hp.irr (by rw [nrm, ← N_cast]; exact_mod_cast h)
  β₁ p _ h := h
  β₂ p hp h h1 h2 := by
    have hc : (p : F[X]) ∣ c ^ 2 := (Prime.dvd_or_dvd hp h1).resolve_right h
    exact h (hA p hp.irr ((dvd_add_left (dvd_mul_of_dvd_left hc _)).1 h2))
  disj p hp h u h1 h2 := by
    rw [std_f₂] at h2
    exact h (hA p hp.irr ((dvd_add_left (dvd_mul_of_dvd_right h1 _)).1 h2))
  ne₁ u hu := (hne u hu).1
  ne₂ u hu := by rw [std_f₂]; exact (hne u hu).2

end

end Polys
