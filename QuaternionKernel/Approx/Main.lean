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

public import QuaternionKernel.Approx.Core
public import QuaternionKernel.Algebra.Level
public import QuaternionKernel.Contracts

/-!
# Strong approximation for `SL₁(D)`
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace QuaternionKernel.Approx

open NumberField IsDedekindDomain
open QuaternionKernel.Algebra (Q emb pi Bd bd_iff Splits norm_pi_pos)

/-! ### Rescaling the structure constants -/

section Scale

variable {F : Type} [CommRing F] {a b a' b' c : F}

/-- The map `(c² a, c² b) → (a, b)`. -/
def resc (c : F) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) : Q F a' b' →+* Q F a b where
  toFun x := ⟨x.re, c * x.imI, c * x.imJ, c ^ 2 * x.imK⟩
  map_one' := by ext <;> simp
  map_mul' x y := by subst ha hb; ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

theorem nrd_resc (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) (x : Q F a' b') :
    nrd (resc c ha hb x) = nrd x := by subst ha hb; simp [resc, nrd]; ring

/-- The induced map on norm-one groups. -/
def rescG (c : F) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) : SL1 a' b' →* SL1 a b where
  toFun g := ⟨resc c ha hb g.val, (nrd_resc ha hb _).trans g.norm_eq⟩
  map_one' := SL1.ext (map_one _)
  map_mul' x y := SL1.ext (map_mul (resc c ha hb) x.val y.val)

end Scale

section ScaleF

variable {F : Type} [Field F] {a b a' b' c : F}

theorem inv_scale (hc : c ≠ 0) (ha : a' = c ^ 2 * a) : a = c⁻¹ ^ 2 * a' := by
  subst ha; field_simp

theorem resc_resc (hc : c ≠ 0) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) (x : Q F a b) :
    resc c ha hb (resc c⁻¹ (inv_scale hc ha) (inv_scale hc hb) x) = x := by
  ext <;> simp [resc] <;> field_simp

theorem resc_ne_zero (hc : c ≠ 0) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) {x : Q F a' b'}
    (hx : x ≠ 0) : resc c ha hb x ≠ 0 := fun h => hx (by
  have e : resc c⁻¹ (inv_scale hc ha) (inv_scale hc hb) (resc c ha hb x) = x := by
    ext <;> simp [resc] <;> field_simp
  rw [← e, h, map_zero])

theorem splits_of_aniso [CharZero F] (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Aniso a b) : Splits a b := by
  rw [QuaternionKernel.Algebra.splits_iff_isotropic ha hb]
  simpa [Aniso, and_comm] using h

theorem splits_scale (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) (h : Splits a b) :
    Splits a' b' := by
  obtain ⟨x, y, h⟩ := h
  exact ⟨c * x, y, by subst ha hb; rw [← h]; ring⟩

end ScaleF

theorem bd_resc {F : Type} [NormedField F] [IsUltrametricDist F] {a b a' b' c : F}
    (hc : ‖c‖ ≤ 1) (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) {t : ℝ} {x : Q F a' b'}
    (hx : Bd t x) : Bd t (resc c ha hb x) := by
  obtain ⟨h0, h1, h2, h3⟩ := bd_iff.1 hx
  have m : ∀ {u w : F}, ‖u‖ ≤ 1 → ‖w‖ ≤ t → ‖u * w‖ ≤ t := fun hu hw => by
    simpa using QuaternionKernel.Algebra.nmul_le hu hw
  exact bd_iff.2 ⟨h0, m hc h1, m hc h2,
    m (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc) h3⟩

/-! ### The adapter -/

variable {k : Type} [Field k] [NumberField k]

theorem map_scale {F : Type} [CommRing F] (f : k →+* F) {a a' : k} {n : ℕ}
    (h : a' = (n : k) ^ 2 * a) : f a' = (n : F) ^ 2 * f a := by rw [h]; simp

/-- A rescaling with integral structure constants. -/
theorem exists_ctx (A : Alg) : ∃ (n : ℕ) (X : Ctx A.k), 0 < n ∧
    X.a = (n : A.k) ^ 2 * A.a ∧ X.b = (n : A.k) ^ 2 * A.b := by
  obtain ⟨n, hn, ha⟩ := exists_den A.a
  obtain ⟨m, hm, hb⟩ := exists_den A.b
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  have hc : ((n * m : ℕ) : A.k) ≠ 0 := Nat.cast_ne_zero.2 hnm.ne'
  refine ⟨n * m, ⟨((n * m : ℕ) : A.k) ^ 2 * A.a, ((n * m : ℕ) : A.k) ^ 2 * A.b, ?_, ?_,
    fun x hx => ?_⟩, hnm, rfl, rfl⟩
  · convert ((itg_nat (n * m)).mul (itg_nat m)).mul ha using 1; push_cast; ring
  · convert ((itg_nat (n * m)).mul (itg_nat n)).mul hb using 1; push_cast; ring
  · rw [← nrd_resc rfl rfl]; exact fun h => resc_ne_zero hc rfl rfl hx (A.aniso _ h)

theorem gamInf_of_reduced (Z : Setup) (hZ : Z.Reduced Z.S) {n : ℕ} {X : Ctx Z.k} (hn : 0 < n)
    (ha : X.a = (n : Z.k) ^ 2 * Z.a) (hb : X.b = (n : Z.k) ^ 2 * Z.b) : X.GamInf Z.S := by
  have hc : (n : Z.k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have ha0 : Z.a ≠ 0 := fun h => X.a_ne (by rw [ha, h, mul_zero])
  have hb0 : Z.b ≠ 0 := fun h => X.b_ne (by rw [hb, h, mul_zero])
  rcases Z.S.eq_empty_or_nonempty with hS | ⟨v, hv⟩
  · obtain ⟨w, hw⟩ : Z.HasReal := by
      rcases hZ.2 with ⟨h1, h2⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
      · rw [hS, Finset.card_empty] at h2; omega
      · exact h
      · rw [hS, Finset.card_empty] at h; omega
    set σ := InfinitePlace.embedding_of_isReal hw
    have hσ : 0 < σ Z.a ∨ 0 < σ Z.b := by
      by_contra h
      push Not at h
      exact w.2 ⟨hw, lt_of_le_of_ne h.1 ((map_ne_zero σ).2 ha0),
        lt_of_le_of_ne h.2 ((map_ne_zero σ).2 hb0)⟩
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    refine Ctx.gamInf_of_real Z.S hw ?_
    change 0 < σ X.a ∨ 0 < σ X.b
    rw [map_scale σ ha, map_scale σ hb]
    exact hσ.imp (mul_pos hn2) (mul_pos hn2)
  · exact Ctx.gamInf_of_fin hv (splits_scale (map_scale _ ha) (map_scale _ hb)
      (splits_of_aniso ((map_ne_zero _).2 ha0) ((map_ne_zero _).2 hb0) (hZ.1 v hv)))

theorem inK_iff_deep (Z : Setup) {v : Place Z.k} {n : ℕ} {g : Z.Gv v} :
    Z.InK v n g ↔ g.val - 1 ∈ QuaternionKernel.Algebra.deep n (Z.Ocomp v) := by
  rw [Setup.InK, QuaternionKernel.Algebra.maxIdeal_pow_smul]

theorem exists_inK (Z : Setup) {n : ℕ} {X : Ctx Z.k} (ha : X.a = (n : Z.k) ^ 2 * Z.a)
    (hb : X.b = (n : Z.k) ^ 2 * Z.b) (v : Place Z.k) (d : ℕ) :
    ∃ d', ∀ g ∈ X.K v d', Z.InK v d (rescG _ (map_scale _ ha) (map_scale _ hb) g) := by
  obtain ⟨C, hC, h⟩ := ((QuaternionKernel.Algebra.isOrder_iff.1 Z.isOrder).toIsLat.isLat_comp v).nbhd
  have hp : 0 < ‖pi v ^ d‖ := by rw [norm_pow]; exact pow_pos (norm_pi_pos v) d
  obtain ⟨d', hd'⟩ := exists_pow_pi_le v (mul_pos hp hC)
  refine ⟨d', fun g hg => (inK_iff_deep Z).2 ?_⟩
  rw [QuaternionKernel.Algebra.mem_scale_iff (QuaternionKernel.Algebra.pi_pow_ne v d)]
  refine h _ ?_
  change Bd C ((pi v ^ d)⁻¹ • (resc _ (map_scale _ ha) (map_scale _ hb) g.val - 1))
  rw [← map_one (resc _ (map_scale _ ha) (map_scale _ hb)), ← map_sub]
  refine ((bd_resc (nv_nat_le v n) _ _ (hg.2.mono hd')).smul _).mono (le_of_eq ?_)
  rw [norm_inv, inv_mul_cancel_left₀ hp.ne']

/-- **Strong approximation** for `SL₁(D)`. -/
theorem approx : QuaternionKernel.Contract.Approx := by
  classical
  intro Z hZ _ T g l
  obtain ⟨n, X, hn, ha, hb⟩ := exists_ctx Z.toAlg
  have hs := Ctx.strong (gamInf_of_reduced Z hZ hn ha hb)
  have hc : ∀ v : Place Z.k, (n : Kv v) ≠ 0 := fun v => Nat.cast_ne_zero.2 hn.ne'
  let φ : ∀ v : Z.Out, X.Gv v.1 →* Z.Gv v.1 := fun v =>
    rescG _ (map_scale _ ha) (map_scale _ hb)
  let ψ : ∀ v : Z.Out, Z.Gv v.1 →* X.Gv v.1 := fun v =>
    rescG _ (inv_scale (hc v) (map_scale _ ha)) (inv_scale (hc v) (map_scale _ hb))
  have hφ : ∀ v (x : X.G), φ v (X.toLoc v.1 x) = Z.toLoc v.1 (rescG _ ha hb x) := fun v x =>
    SL1.ext (by
      change (⟨_, (n : Kv v.1) * emb v.1 _, (n : Kv v.1) * emb v.1 _,
        (n : Kv v.1) ^ 2 * emb v.1 _⟩ : Z.Dv v.1) = ⟨_, emb v.1 ((n : Z.k) * _),
        emb v.1 ((n : Z.k) * _), emb v.1 ((n : Z.k) ^ 2 * _)⟩
      simp only [map_mul, map_pow, map_natCast]; rfl)
  let d := T.sup fun v => expo v.1 l.1
  have hL := (QuaternionKernel.Algebra.isOrder_iff.1 Z.isOrder).toIsLat
  obtain ⟨x, hx, hx'⟩ := hs.transfer
    (fun v m g => Z.InK v.1 (if m = 0 then 0 else d) (φ v g))
    (fun v m => exists_inK Z ha hb v.1 _) (outOf Z.S hL.finite_comp_ne.toFinset)
    (fun v hv g hg => by
      have he : Z.Ocomp v.1 = QuaternionKernel.Algebra.std (Ov v.1) _ _ :=
        not_not.1 fun h => hv (mem_outOf.2 ((Set.Finite.mem_toFinset _).2 h))
      rw [ite_eq_left rfl, inK_iff_deep, QuaternionKernel.Algebra.deep_zero, he, QuaternionKernel.Algebra.mem_std_ov]
      have := hg.2
      rw [pow_zero] at this
      change Bd 1 (resc _ (map_scale _ ha) (map_scale _ hb) g.val - 1)
      rw [← map_one (resc _ (map_scale _ ha) (map_scale _ hb)), ← map_sub]
      exact bd_resc (nv_nat_le v.1 n) _ _ this)
    T (fun v => ψ v (g v)) 1
  refine ⟨rescG _ ha hb x, fun v hv => ?_, fun v hv => ?_⟩
  · have := hx v hv
    have e : φ v (ψ v (g v)) = g v := SL1.ext (resc_resc (hc v) _ _ _)
    simp only [one_ne_zero, ite_false, map_mul, map_inv, e] at this
    change Z.InK v.1 d ((g v)⁻¹ * φ v (X.toLoc v.1 x)) at this
    rw [hφ, inK_iff_deep] at this
    exact (inK_iff_deep Z).2 (QuaternionKernel.Algebra.deep_anti (Finset.le_sup (f := fun v : Z.Out =>
      expo v.1 l.1) hv) this)
  · have := hx' v hv
    change Z.InK v.1 0 (φ v (X.toLoc v.1 x)) at this
    rwa [hφ] at this

end QuaternionKernel.Approx

end
