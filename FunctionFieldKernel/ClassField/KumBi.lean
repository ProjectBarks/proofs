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

import all FunctionFieldKernel.ClassField.Exposed

public import FunctionFieldKernel.ClassField.Kum

/-! The one-place theorem at a tamely ramified place. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ClassField

open TauCeti Filter
open scoped Topology

noncomputable section

section
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [FiniteDimensional K L]
attribute [local instance] algC

/-- `g` fixes `w` and acts trivially on its residues. -/
def Inr (w : Pl F L) (g : Gal(L/K)) : Prop := g • w = w ∧ ∀ x, Deep w 0 x → Deep w 1 (g x - x)

theorem Deep.trans' {v : Pl F K} {a : ℤ} {x y z : K} (h : Deep v a (x - y))
    (h' : Deep v a (y - z)) : Deep v a (x - z) := by simpa using h.add h'

theorem Deep.symm' {v : Pl F K} {a : ℤ} {x y : K} (h : Deep v a (x - y)) : Deep v a (y - x) := by
  simpa using h.neg

theorem Inr.pow [FF F K] [FF F L] [Finite F] [IsGalois K L] {w : Pl F L} {g : Gal(L/K)} (h : Inr w g) (i : ℕ) : Inr w (g ^ i) := by
  refine ⟨smul_pow_fix h.1 i, fun x hx => ?_⟩
  induction i with
  | zero => simpa using deep_zero
  | succ i ih =>
    rw [pow_succ', AlgEquiv.mul_apply]
    exact (h.2 _ ((deep_fix (smul_pow_fix h.1 i)).2 hx)).trans' ih

theorem exists_pow_of_orderOf {G : Type} [Group G] {g : G} {l i : ℕ} (hl : l.Prime)
    (hg : orderOf g = l) (hi : g ^ i ≠ 1) : ∃ k : ℕ, (g ^ i) ^ k = g := by
  obtain ⟨k, hk⟩ := exists_mult hl (c := i) (fun h => hi ((pow_dvd_iff hg i).2
    (Int.natCast_dvd_natCast.1 h))) 1
  refine ⟨k, ?_⟩
  rw [← pow_mul]
  conv_rhs => rw [← pow_one g]
  rw [pow_eq_pow_iff_modEq, hg, Nat.modEq_iff_dvd, mul_comm]
  exact_mod_cast hk

theorem tr_one {E : Type} [Field E] (s : E ≃+* E) (n : ℕ) : tr s n 1 = n := by simp [tr]

theorem deep_one_alg {w : Pl F L} {x : K} (h : Deep (dn K w) 1 (x - 1)) :
    Deep w 1 (algebraMap K L x - 1) :=
  (deep_sub_one_alg (w := w) |>.2 h).mono (by rw [mul_one]; exact_mod_cast ram_pos w)

theorem exists_pow_rootU {E : Type} [Field E] {ζ ξ : Eˣ} {l : ℕ} (hl : 0 < l)
    (hζ : IsPrimitiveRoot (ζ : E) l) (hξ : ξ ^ l = 1) : ∃ i : ℕ, ζ ^ i = ξ := by
  obtain ⟨i, hi⟩ := exists_pow_root (E := E) hl hζ (ξ := (ξ : E)) (by
    rw [← Units.val_pow_eq_pow_val, hξ, Units.val_one])
  exact ⟨i, Units.ext (by rw [Units.val_pow_eq_pow_val, hi])⟩

end

namespace Bi

variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M]
  [IsScalarTower F K M] [FiniteDimensional K M] [FF F K] [FF F M] [Finite F] [IsGalois K M]
attribute [local instance] algC
variable {B : Bi F K M}

theorem isDeep_of (hl0 : (B.l : M) ≠ 0) (W : Pl F M) {a : Kˣ}
    (h : Deep (dn K W) 1 ((a : K) - 1)) : B.IsDeep W a :=
  ⟨1, 0, ⟨map_one _, deep_one' W, by rwa [tr_one], by rw [tr_one, ord_natCast]; rfl⟩, by
    simpa using deep_one_alg (w := W) h⟩

theorem ord_b {b : Kˣ} {y : Mˣ} (hb : cn (gal B.τ) B.m y = inc K M b) {W : Pl F M}
    (he : ram K W = B.l) (hσ : B.σ • W = W) {f : ℕ} (hf : B.m = B.β (dn K W) * f) :
    (B.l : ℤ) * (dn K W).ord b = f * W.ord (cn (gal B.τ) (B.β (dn K W)) y) := by
  have h5 := ord_cn_inv W (gal (B.τ ^ B.β (dn K W))) (fun x => ord_dec (fix_τ hσ) x) f
    (cn (gal B.τ) (B.β (dn K W)) y)
  rwa [← it_gal, cn_mul, ← hf, hb, ord_inc, he] at h5

omit [FF F K] in
theorem arith_aux {l β f m A Y i j : ℤ} (hβ : β * f ≠ 0) (hm : m = β * f) (h1 : l * A = f * (l * i + Y))
    (h2 : β * A = m * j) : l ∣ Y := by
  have h3 : β * f * (l * j) = β * f * (l * i + Y) := by
    subst hm; linear_combination (-l) * h2 + β * h1
  exact ⟨j - i, by linear_combination -mul_left_cancel₀ hβ h3⟩

variable (hσc : Acts F B.σ 0) (hτc : ∀ j, Acts F (B.τ ^ j) 0 → B.m ∣ j)
include hσc hτc

theorem dvd_of_acts' {i j : ℕ} (h : Acts F (B.σ ^ i * B.τ ^ j) 0) : B.m ∣ j :=
  hτc j (acts_of_fix fun x hx => by
    have h0 : Acts F (B.σ ^ i) 0 := by simpa using hσc.pow i
    have := h.fix hx
    rwa [AlgEquiv.mul_apply, h0.fix (cst_gal _ hx)] at this)

theorem inr_σ {W : Pl F M} (he : ram K W ≠ 1) : Inr W B.σ := by
  obtain ⟨g, h1, hg⟩ := exists_inertia (K := K) W he
  obtain ⟨i, j, rfl⟩ := B.gen g
  obtain ⟨c, rfl⟩ := dvd_of_acts' hσc hτc (acts_of_inertia (w := W) hg.2)
  rw [pow_mul, B.τ_pow, one_pow, mul_one] at h1 hg
  obtain ⟨k, hk⟩ := exists_pow_of_orderOf B.prime B.orderOf_σ h1
  exact hk ▸ Inr.pow hg k

theorem dvd_ine (W : Pl F M) : B.m ∣ B.β (dn K W) * ine K W := by
  obtain ⟨α, hα⟩ := B.exists_frob W
  have h : Acts F ((B.σ ^ α * B.τ ^ B.β (dn K W)) ^ ine K W) 0 := by
    refine (hα.acts.pow _).congr ?_
    obtain ⟨ζ, hζ, -, -, hmod⟩ := exists_gen_cst (F := F) (K := M)
    have h1 := (hα.pow (ine K W) (deep_cst W hζ)).2
    rw [← deg_up] at h1
    have h2 := eq_of_cst (cst_gal _ hζ) hζ (h1.trans' (deep_pow_card (deep_cst W hζ)))
    rw [(hα.acts.pow _) ζ hζ] at h2
    simpa using hmod _ 0 (by simpa using h2)
  rw [B.mul_pow'] at h
  exact dvd_of_acts' hσc hτc h

variable {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) B.l)
include hζ

theorem exists_lroot {W : Pl F M} (he : ram K W ≠ 1) (hm : B.l * B.β (dn K W) ∣ B.m) {a : Kˣ}
    (ha : (dn K W).ord a = 0) :
    ∃ (s : W.Completionˣ) (t : M), s ^ B.l = toC W (inc K M a) ∧
      cn (au (cAut B.σ (inr_σ hσc hτc he).1)) B.l s = toC W (inc K M a) ∧ Deep W 0 t ∧
      Deep W 1 (t ^ B.l - algebraMap K M a) ∧
      Deep (cp W) 1 ((s : W.Completion) - algebraMap M _ t) := by
  have hI := inr_σ hσc hτc he
  have hζ' : IsPrimitiveRoot (algebraMap K M ζ) B.l :=
    hζ.map_of_injective (algebraMap K M).injective
  have hdiv : B.l ∣ ine K W := Nat.dvd_of_mul_dvd_mul_left (B.β_pos _)
    (mul_comm B.l _ ▸ hm.trans (dvd_ine hσc hτc W))
  obtain ⟨t, ht, hta⟩ := exists_approx_root W B.l_pos hζ hdiv a ha
  have ha' : W.ord (inc K M a) = 0 := ord_inc_eq_zero.2 ha
  obtain ⟨s, hs, hst⟩ := exists_root_C W B.l_pos (natCast_ne_zero_of_root B.l_pos hζ')
    (inc K M a) ha' ht hta
  refine ⟨s, t, hs, ?_, ht, hta, hst⟩
  rw [cn_fixed _ (root_fix hI.1 B.l_pos hζ' (gal_inc _ _) ha' hs hst (hI.2 t ht)), hs]

/-- The one-place theorem at a ramified place for a unit `a`. -/
theorem one_place_ram {θ : Mˣ} (hθ : gal B.σ θ / θ = inc K M ζ) (a : Kˣ) (W₀ : Pl F M)
    (he₀ : ram K W₀ = B.l) (hσ₀ : B.σ • W₀ = W₀) (ha₀ : (dn K W₀).ord a = 0)
    (hθ₀ : ¬ (B.l : ℤ) ∣ W₀.ord θ)
    (hm : ∀ W : Pl F M, (ram K W ≠ 1 ∨ (dn K W).ord a ≠ 0) →
      B.l * B.β (dn K W) ∣ B.m)
    (hdeep : ∀ W : Pl F M, ram K W ≠ 1 → dn K W ≠ dn K W₀ → Deep (dn K W) 1 ((a : K) - 1))
    (hunr : ∀ W : Pl F M, ram K W = 1 → ∀ γ : ℕ,
      IsFrob K W (B.σ ^ γ * B.τ ^ B.β (dn K W)) → (B.l : ℤ) ∣ γ * (dn K W).ord a) :
    ∃ r : K, Deep (dn K W₀) 0 r ∧ Deep (dn K W₀) 1 (r ^ B.l - a) := by
  have hζ' : IsPrimitiveRoot (algebraMap K M ζ) B.l :=
    hζ.map_of_injective (algebraMap K M).injective
  have hl0 := natCast_ne_zero_of_root B.l_pos hζ'
  have hne₀ : ram K W₀ ≠ 1 := he₀ ▸ B.prime.ne_one
  obtain ⟨x, hx⟩ := B.hasse a fun W e hσ h => by
    by_cases he : ram K W = 1
    · exact absurd hσ (B.not_fix he (hm W (Or.inr (h.resolve_left (not_not.2 he)))))
    by_cases hW : dn K W = dn K W₀
    · obtain ⟨s, -, -, hc, -⟩ := exists_lroot hσc hτc hζ he (hm W (Or.inl he)) (hW ▸ ha₀)
      exact exists_approx_pre hσ _ hc e
    · exact (isDeep_of hl0 W (hdeep W he hW)).pre hσ e
  obtain ⟨y, b, T, hb⟩ := B.exists_tr a hx
  have hb₀ : (B.m : ℤ) ∣ B.β (dn K W₀) * (dn K W₀).ord b := by
    refine B.dvd_of_forall_ne b _ fun w hw => ?_
    obtain ⟨W, rfl⟩ : ∃ W : Pl F M, dn K W = w := ⟨_, dn_abv w⟩
    rcases B.ram_cases W with he | ⟨he, hσ⟩
    · obtain ⟨γ, hγ⟩ := B.exists_frob W
      exact (B.dvd_iff (B.grid T hb he hγ)).1 (hunr W he γ hγ)
    · have hne : ram K W ≠ 1 := he ▸ B.prime.ne_one
      exact (isDeep_of hl0 W (hdeep W hne hw)).dvd T hb he hσ
        ((dvd_mul_left _ _).trans (hm W (Or.inl hne)))
  have hm₀ := hm W₀ (Or.inl hne₀)
  obtain ⟨s, t, hs, hc, ht, hta, hst⟩ := exists_lroot hσc hτc hζ hne₀ hm₀ ha₀
  obtain ⟨f, hf⟩ := (dvd_mul_left _ _).trans hm₀
  set τ' := B.τ ^ B.β (dn K W₀) with hτ'
  have T' := T.rel_iter B.c (B.β (dn K W₀))
  rw [it_gal] at T'
  have hper : τ' ^ f = 1 := by rw [hτ', ← pow_mul, ← hf, B.τ_pow]
  have hζC : IsPrimitiveRoot ((toC W₀ (inc K M ζ) : W₀.Completionˣ) : W₀.Completion) B.l :=
    hζ'.map_of_injective (algebraMap M W₀.Completion).injective
  obtain ⟨k, hk⟩ := exists_pow_rootU B.l_pos hζC (ξ := au (cAut τ' (fix_τ hσ₀)) s / s) (by
    rw [div_pow, ← map_pow, hs, au_cAut, gal_inc, div_self'])
  obtain ⟨z, hz, hzo⟩ := exists_fix_ord' (d := θ ^ k) hσ₀ B.l_pos B.orderOf_σ (fix_τ hσ₀)
    (B.commute.pow_right _).eq hper T' hc (by rw [← hk, twist_pow hθ, map_pow])
  obtain ⟨i, hi⟩ := B.fix_ord W₀ z he₀ hσ₀ hz
  obtain ⟨j, hj⟩ := hb₀
  have h5 := ord_b hb he₀ hσ₀ hf
  rw [hzo, hi, ord_powUA] at h5
  have h6 := arith_aux (by rw [← Nat.cast_mul, ← hf]; exact_mod_cast B.m_pos.ne') (by exact_mod_cast hf) h5 hj
  obtain ⟨c, rfl⟩ := Int.natCast_dvd_natCast.1 (dvd_of_dvd_mul B.prime hθ₀ h6)
  have hfix : au (cAut τ' (fix_τ hσ₀)) s = s := by
    have : ζ ^ B.l = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one]; rfl)
    rw [← div_eq_one, ← hk, pow_mul, ← map_pow (toC W₀), ← map_pow (inc K M), this]
    simp
  have ht1 : Deep W₀ 1 (τ' t - t) := by
    have h1 := (cAut_iso (fix_τ hσ₀)).deep.2 hst
    rw [map_sub, cAut_apply, ← coe_au, hfix] at h1
    rw [← deep_C, map_sub]
    exact h1.symm'.trans' hst
  obtain ⟨α, hα⟩ := B.exists_frob W₀
  have ht2 : Deep W₀ 1 (t ^ Nat.card F ^ (dn K W₀).degree - t) := by
    have h1 := hα.2 t ht
    rw [AlgEquiv.mul_apply] at h1
    have h2 := ((inr_σ hσc hτc hne₀).pow α).2 _ ((deep_fix (fix_τ hσ₀)).2 ht)
    exact h1.symm'.trans' (h2.trans' ht1)
  obtain ⟨r, hr, hrt⟩ := exists_res_below W₀ ht ht2
  refine ⟨r, hr, ?_⟩
  rw [← deep_alg1 (w := W₀), map_sub, map_pow]
  exact (deep_pow_sub ht (deep_alg0.2 hr) hrt B.l).symm'.trans' hta

end Bi

end

end ClassField
