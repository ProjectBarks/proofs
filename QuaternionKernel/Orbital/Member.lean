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

public import QuaternionKernel.Orbital.Emb

/-!
# The algebraic side of Lemma 17

For an embedding `ψ` with `ψ (m O_L) ⊆ O`: `ψ t` lies in `Γ`, is congruent to one, commutes
with the images of admissible S-units, and has a scalar multiple in `O` of the right
valuation at each place of `S`.
-/

@[expose] public section

open NumberField IsDedekindDomain

namespace QuaternionKernel.Orbital

noncomputable section

set_option linter.unusedSectionVars false

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [_root_.Algebra k L]

/-- The field `k(√F)` exists. -/
theorem exists_quad_root {F : k} (hF : ¬ IsSquare F) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : _root_.Algebra k L) (_ : Quad k L) (r : L),
      r ^ 2 = algebraMap k L F := by
  have : Fact (∀ r : k, r ^ 2 ≠ F + 0 * r) := ⟨fun r h => hF ⟨r, by rw [← sq, h]; ring⟩⟩
  have : NumberField (QuadraticAlgebra k F 0) := NumberField.of_module_finite k _
  obtain ⟨Q⟩ := exists_quad (k := k) (L := QuadraticAlgebra k F 0)
    (QuadraticAlgebra.finrank_eq_two _ _)
  refine ⟨_, _, _, _, Q, QuadraticAlgebra.omega, ?_⟩
  rw [QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero,
    ← _root_.Algebra.algebraMap_eq_smul_one]

/-! ## Denominators -/

/-- An ideal supported on `W` contains an element supported on `W`. -/
theorem exists_supp_mem {W : Set (Place k)} {J : Ideal (𝓞 k)} (hJ : J ≠ ⊥)
    (h : ∀ v : Place k, v ∉ W → ¬ J ≤ v.asIdeal) : ∃ s ∈ J, Supp W s := by
  have hn : Fintype.card (ClassGroup (𝓞 k)) ≠ 0 := Fintype.card_ne_zero
  have hp : (J ^ Fintype.card (ClassGroup (𝓞 k))).IsPrincipal := by
    have hm : J ∈ nonZeroDivisors (Ideal (𝓞 k)) := mem_nonZeroDivisors_of_ne_zero hJ
    let I : nonZeroDivisors (Ideal (𝓞 k)) := ⟨J, hm⟩ ^ Fintype.card (ClassGroup (𝓞 k))
    have h1 : ClassGroup.mk0 I = 1 := by rw [map_pow]; exact pow_card_eq_one
    exact (ClassGroup.mk0_eq_one_iff I.2).1 h1
  obtain ⟨s, hs⟩ := hp
  have hs' : J ^ Fintype.card (ClassGroup (𝓞 k)) = Ideal.span {s} := hs
  refine ⟨s, Ideal.pow_le_self hn (hs' ▸ Ideal.mem_span_singleton_self s), ?_, fun v hv => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ hJ (hs'.trans (Ideal.span_singleton_eq_bot.2 rfl))
  · by_contra hvW
    refine h v hvW ?_
    have : v.asIdeal ∣ J ^ Fintype.card (ClassGroup (𝓞 k)) := by
      rw [hs']; exact Ideal.dvd_span_singleton.2 hv
    exact Ideal.le_of_dvd (v.prime.dvd_of_dvd_pow this)

/-- An `S`-integer has a denominator supported on `S`. -/
theorem exists_denom {W : Set (Place k)} {x : k}
    (hx : ∀ v : Place k, v ∉ W → v.valuation k x ≤ 1) :
    ∃ s n : 𝓞 k, Supp W s ∧ (s : k) * x = n := by
  let J : Ideal (𝓞 k) :=
    { carrier := {s | IsIntegral ℤ (algebraMap (𝓞 k) k s * x)}
      add_mem' := fun {a b} ha hb => by
        change IsIntegral ℤ (algebraMap (𝓞 k) k (a + b) * x)
        rw [map_add, add_mul]; exact IsIntegral.add ha hb
      zero_mem' := by
        change IsIntegral ℤ (algebraMap (𝓞 k) k (0) * x)
        rw [map_zero, zero_mul]; exact isIntegral_zero
      smul_mem' := fun c a ha => by
        change IsIntegral ℤ (algebraMap (𝓞 k) k (c * a) * x)
        rw [map_mul, mul_assoc]; exact c.isIntegral_coe.mul ha }
  have hJ : J ≠ ⊥ := by
    obtain ⟨y, hy, hi⟩ := IsAlgebraic.exists_integral_multiple
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).2 (_root_.Algebra.IsAlgebraic.isAlgebraic x))
    refine (Submodule.ne_bot_iff _).2 ⟨y, ?_, by exact_mod_cast hy⟩
    change IsIntegral ℤ (algebraMap (𝓞 k) k (y) * x)
    rwa [map_intCast, ← zsmul_eq_mul]
  obtain ⟨s, hs, hW⟩ := exists_supp_mem (W := W) hJ fun v hv hle => by
    obtain ⟨n, b, h⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) x (hx v hv)
    refine b.2 (hle ?_)
    change IsIntegral ℤ (algebraMap (𝓞 k) k (b) * x)
    rw [mul_comm]
    exact (show x * (algebraMap (𝓞 k) k b) = n from h) ▸ n.isIntegral_coe
  exact ⟨s, mkInt _ hs, hW, rfl⟩

/-! ## Admissible elements -/

variable (m : 𝓞 k) in
/-- `x ∈ O_k + m O_L`. -/
def Adm (x : L) : Prop := ∃ (a : 𝓞 k) (y : 𝓞 L), x = toL k L a + toL k L m * y

variable {m : 𝓞 k}

theorem adm_mul {x : L} (hx : IsIntegral ℤ x) : Adm m (toL k L m * x) :=
  ⟨0, mkInt x hx, by simp⟩

theorem adm_of_eq_one {x : L} (hm : m = 1) (hx : IsIntegral ℤ x) : Adm m x := by
  subst hm; simpa using adm_mul (m := (1 : 𝓞 k)) hx

namespace Quad

variable (Q : Quad k L)

/-- Coordinates: `x + y √F` has norm `x² - F y²` and trace `2x`. -/
theorem coords_spec {F : k} (hF : ¬ IsSquare F) {r : L} (hr : r ^ 2 = algebraMap k L F)
    (x y : k) :
    (algebraMap k L x + algebraMap k L y * r) * Q.σ (algebraMap k L x + algebraMap k L y * r) =
      algebraMap k L (x * x - F * (y * y)) ∧
    Q.tr (algebraMap k L x + algebraMap k L y * r) = 2 * x := by
  simp only [map_add, map_mul, map_sub, AlgEquiv.commutes, Q.σ_root hF hr]
  refine ⟨by linear_combination (-(algebraMap k L y) ^ 2) * hr, Q.tr_eq ?_⟩
  rw [map_mul, map_ofNat, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
    Q.σ_root hF hr]; ring

/-- A norm-one element with `S`-integral trace has an `S`-denominator. -/
theorem exists_denom_of_tr {W : Set (Place k)} {x : L} (hx : x * Q.σ x = 1)
    (ht : ∀ v : Place k, v ∉ W → v.valuation k (Q.tr x) ≤ 1) :
    ∃ s : 𝓞 k, Supp W s ∧ IsIntegral ℤ (toL k L s * x) := by
  obtain ⟨s, n, hs, hn⟩ := exists_denom ht
  refine ⟨s, hs, isIntegral_of_quad (isIntegral_toL n) (isIntegral_toL (L := L) (s ^ 2)) ?_⟩
  have e : toL k L n = toL k L s * algebraMap k L (Q.tr x) := by
    rw [toL_apply, toL_apply, ← hn, map_mul]
  rw [e, map_pow]
  linear_combination toL k L s ^ 2 * Q.sq_eq hx

variable {a b : k} (ψ : L →ₐ[k] Quat a b) {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)}

theorem map_mem_of_adm (hO : IsOrder O) (hψ : ∀ y : 𝓞 L, ψ (toL k L m * y) ∈ O) {x : L}
    (hx : Adm m x) : ψ x ∈ O := by
  obtain ⟨s, y, rfl⟩ := hx
  rw [map_add, ← mul_one (toL k L s), map_toL, map_one]
  exact O.add_mem (O.smul_mem s hO.one_mem) (hψ y)

/-- Stabilizers lie in `U^1`. -/
theorem exists_U1_of_commute (hD : Aniso a b) (hO : IsOrder O) {x : L} (hx : Q.σ x ≠ x)
    {g : SL1 a b} (hg : g.val * ψ x = ψ x * g.val) (hgO : g.val ∈ O) :
    ∃ u ∈ Q.U1, ψ u = g.val := by
  obtain ⟨y, hy, e⟩ := Q.exists_of_commute ψ hD hx hg
  rw [← e] at hgO ⊢
  obtain ⟨u, hu, rfl⟩ := Q.exists_U1 hy (isIntegral_of_map_mem ψ hO hgO)
  exact ⟨u, hu, rfl⟩

end Quad

/-- Conjugating `ψ x` onto `ψ' x` conjugates the embeddings. -/
theorem conj_eq_of_conj {Q : Quad k L} {a b : k} {ψ ψ' : L →ₐ[k] Quat a b} {x : L}
    (hx : Q.σ x ≠ x) (h : SL1 a b) (hc : h.val * ψ x * star h.val = ψ' x) (y : L) :
    h.val * ψ y * star h.val = ψ' y := by
  obtain ⟨s, t, rfl⟩ := Q.exists_coords hx y
  have h1 : h.val * star h.val = 1 := by rw [q_mul_star, h.norm_eq, map_one]
  simp only [map_add, map_mul, AlgHom.commutes]
  rw [mul_add, add_mul, ← _root_.Algebra.commutes s, mul_assoc, h1, mul_one, ← mul_assoc,
    ← _root_.Algebra.commutes t, mul_assoc (algebraMap k _ t), mul_assoc (algebraMap k _ t), hc]

/-! ## The family member -/

namespace Fam

variable {Q : Quad k L} (f : Fam Q) {a b : k} (ψ : L →ₐ[k] Quat a b)
  {O : Submodule (𝓞 k) (Quat a b)} {W : Set (Place k)}

/-- The radicand `F`. -/
abbrev F : 𝓞 k := f.z * (f.A + f.c ^ 2 * f.z)

/-- `ψ t`. -/
def g : SL1 a b := Q.toG ψ f.t f.t_mul_σ

theorem tr_g : (f.g ψ).tr = trT f.A f.c f.z := (Q.tr_toG ψ _ _).trans f.tr_t

theorem g_mem (hO : IsOrder O) (hψ : ∀ y : 𝓞 L, ψ (toL k L m * y) ∈ O) (hA : Supp W f.A)
    (hm : m ∣ f.c) : f.g ψ ∈ gammaW hO W := by
  obtain ⟨y, hy⟩ := f.exists_sub_one_of_dvd hm
  refine Q.toG_mem ψ hO _ hA (Quad.map_mem_of_adm ψ hO hψ ⟨f.A, y, ?_⟩)
  rw [← hy]; ring

/-- `ψ t ≡ 1` modulo `I` when `m d ∣ c` and `d ∈ I`. -/
theorem g_mem_cong (hO : IsOrder O) (hψ : ∀ y : 𝓞 L, ψ (toL k L m * y) ∈ O)
    (hA : Supp W f.A) {I : Ideal (𝓞 k)} {d : 𝓞 k} (hd : d ∈ I) (hm : m * d ∣ f.c)
    (hg : f.g ψ ∈ gammaW hO W) : (⟨f.g ψ, hg⟩ : gammaW hO W) ∈ congW hO W I := by
  obtain ⟨y, hy⟩ := f.exists_sub_one_of_dvd hm
  refine ⟨f.A, hA, ?_⟩
  change f.A • (ψ f.t - 1) ∈ I • O
  rw [← map_one ψ, ← map_sub, ← Quad.map_toL, hy, map_mul (toL k L), mul_comm (toL k L m), mul_assoc,
    Quad.map_toL]
  exact Submodule.smul_mem_smul hd (hψ y)

/-- The commuting element attached to an admissible witness. -/
theorem exists_commute (hO : IsOrder O) (hψ : ∀ y : 𝓞 L, ψ (toL k L m * y) ∈ O) {x : L}
    (hx : x * Q.σ x = 1) {s : 𝓞 k} (hs : Supp W s) (hadm : Adm m (toL k L s * x)) :
    ∃ g' ∈ gammaW hO W, g' * f.g ψ = f.g ψ * g' ∧ g'.tr = Q.tr x :=
  ⟨_, Q.toG_mem ψ hO hx hs (Quad.map_mem_of_adm ψ hO hψ hadm),
    SL1.ext (by change ψ x * ψ f.t = ψ f.t * ψ x; rw [← map_mul, ← map_mul, mul_comm]),
    Q.tr_toG ψ x hx⟩

/-- At a place `v` with `ord A = j + ord 4`: `ord (tr t) = -j` and some multiple of `ψ t`
by a scalar of order `j` lies in `O`. -/
theorem exists_scalar_mem {v : Place k} {j : ℕ} (hj : 1 ≤ j)
    (hψ : ∀ y : 𝓞 L, ψ (toL k L m * y) ∈ O) (hm : m ∉ v.asIdeal) (hc : f.c ∉ v.asIdeal)
    (hz : f.z ∉ v.asIdeal)
    (hA : v.valuation k f.A = WithZero.exp (-(j : ℤ)) * v.valuation k 4) :
    v.valuation k (f.g ψ).tr = WithZero.exp (j : ℤ) ∧
      ∃ s : 𝓞 k, v.valuation k s = WithZero.exp (-(j : ℤ)) ∧ s • (f.g ψ).val ∈ O := by
  have hlt : v.valuation k f.A < v.valuation k 4 := by
    rw [hA]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (val_four_ne v))
      (WithZero.exp_lt_one_iff.2 (by omega))
  obtain ⟨s, hs, hi⟩ := f.exists_scalar hc hz hlt
  have ht := val_trT_exp hj hc hz hA
  refine ⟨by rwa [tr_g], m * s, ?_, ?_⟩
  · rw [val_int, map_mul, ← val_int v s, v.intValuation_eq_one_iff.2 hm, one_mul,
      WithZero.exp_neg, ← one_div, eq_div_iff WithZero.exp_ne_zero, ← ht, hs]
  · change (m * s) • ψ f.t ∈ O
    rw [← Quad.map_toL, map_mul (toL k L), mul_assoc]
    exact hψ (mkInt _ hi)

end Fam

/-- The split places of `L` are those of `Inf` when `F < 0` exactly on `Om`. -/
def Fam.split (D : Alg) {L : Type} [Field L] [NumberField L] [_root_.Algebra D.k L] {Q : Quad D.k L}
    (f : Fam Q) (hF : ∀ w (hw : w.IsReal), D.Om w ↔
      InfinitePlace.embedding_of_isReal hw (f.F : D.k) < 0) : Split Q D.Inf :=
  Q.splitOf Subtype.val Subtype.val_injective fun v => by
    rw [show (under D.k v ∈ Set.range (Subtype.val : D.Inf → _)) ↔ ¬ D.Om (under D.k v) from
      ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩]
    rcases (under D.k v).isReal_or_isComplex with hw | hw
    · rw [Ne, Q.conj_eq_iff_neg f.nonsq f.r_sq hw, hF _ hw]
    · exact iff_of_true (Q.moved_of_isComplex hw)
        fun h => InfinitePlace.not_isReal_iff_isComplex.2 hw h.1

end

end QuaternionKernel.Orbital
