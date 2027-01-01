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

public import CubicKernel.Base
public import CubicKernel.Orbital.Roots
public import CubicKernel.Orbital.Fld

@[expose] public section

/-! # The orbital lower bound -/

set_option linter.all false

namespace CubicKernel.Arith.Ob

open NumberField Module Finset Filter CubicKernel.Core CubicKernel.Core.MPf CubicKernel.Core.Sh Sv

noncomputable section

open CubicKernel.Layers (mat sl_ext mat_mul)
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open Matrix (diagonal diagonal_mul_diagonal)

/-! ### Constants -/

/-- The uniform constants. -/
structure Consts (Z : Setup) (C₀ C B : ℝ) : Prop where
  cob : ∀ g : SL3 ℝ, ∃ γ : Z.Gamma, sz Z (toSL Z γ * g : SL3 ℝ) ≤ C₀
  le : C₀ ≤ C
  right : ∀ (s : Fin 3 → ℝ) (g : SL3 ℝ), s 0 * s 1 * s 2 = 1 → (∀ i, |s i| ≤ 3) →
    sz Z g ≤ C₀ → sz Z (dgm s * g⁻¹ : SL3 ℝ) ≤ C
  B0 : 0 ≤ B
  diff : ∀ g g' : SL3 ℝ, sz Z g ≤ C₀ → sz Z g' ≤ C₀ → ∀ i, |mat (g⁻¹ * g') i i| ≤ B

theorem exists_consts (Z : Setup) : ∃ C₀ C B, Consts Z C₀ C B := by
  obtain ⟨C₀, h0⟩ := exists_cobounded (Z := Z)
  obtain ⟨C₁, h1⟩ := bd_inv (Z := Z) C₀
  obtain ⟨C₂, h2⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) 3).exists_bound_of_continuousOn
    (f := fun s : Fin 3 → ℝ => cR Z (diagonal s))
    ((cont_cR (Z := Z)).comp (Continuous.matrix_diagonal continuous_id)).continuousOn
  obtain ⟨C₃, h3⟩ := bd_mul (Z := Z) C₂ C₁
  obtain ⟨C₄, h4⟩ := bd_mul (Z := Z) C₁ C₀
  obtain ⟨B, hB⟩ := bd_sz (Z := Z) (fun A : M3 ℝ => A.diag)
    (Continuous.matrix_diag continuous_id) C₄
  refine ⟨C₀, max C₀ C₃, max B 0, h0, le_max_left _ _, fun s g hs hs3 hg => ?_,
    le_max_right _ _, fun g g' hg hg' i => ?_⟩
  · have : sz Z (mat (dgm s)) ≤ C₂ := by
      rw [mat_dgm hs]
      exact h2 s (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 hs3))
    exact (h3 _ _ this (h1 g hg)).trans (le_max_right _ _)
  · exact (norm_le_pi_norm (mat (g⁻¹ * g')).diag i).trans
      ((hB _ (h4 _ _ (h1 g hg) hg')).trans (le_max_left _ _))

/-! ### Coordinates on the log space -/

variable {L : Type} [Field L] [NumberField L]

/-- The coordinates of `p` in the order of the embeddings. -/
def co (E : Emb L) (p : logSpace L) : Fin 3 → ℝ := fun i => ext3 p (E.pl i)

theorem co_sum (E : Emb L) (p : logSpace L) : co E p 0 + co E p 1 + co E p 2 = 0 := by
  have := (Equiv.ofBijective E.pl ⟨E.pl_inj, E.pl_surj⟩).sum_comp (ext3 p)
  rw [sum_ext3, Fin.sum_univ_three] at this
  exact this

theorem mult_one (E : Emb L) (w : InfinitePlace L) : w.mult = 1 :=
  (E.totallyReal.isReal w).mult_eq_one

theorem co_log (E : Emb L) (w : (𝓞 L)ˣ) (i : Fin 3) :
    co E (logEmbedding L (Additive.ofMul w)) i = Real.log (E.σ i (w : L)) := by
  rw [co, ext3_log (mult_one E)]
  have := E.pl_apply i w
  change Real.log (E.pl i ((w : 𝓞 L) : L)) = _
  rw [this, Real.log_abs]; rfl

theorem abs_le_of_sum {x : Fin 3 → ℝ} {B : ℝ} (h : x 0 + x 1 + x 2 = 0) (hx : ∀ i, x i ≤ B)
    (hB : 0 ≤ B) (i : Fin 3) : |x i| ≤ 2 * B := by
  have k0 := hx 0
  have k1 := hx 1
  have k2 := hx 2
  have : -2 * B ≤ x 0 ∧ -2 * B ≤ x 1 ∧ -2 * B ≤ x 2 := by
    refine ⟨by linarith, by linarith, by linarith⟩
  have hi : -2 * B ≤ x i := by fin_cases i; exacts [this.1, this.2.1, this.2.2]
  exact abs_le.2 ⟨by linarith, by linarith [hx i]⟩

/-- If `diag(d) exp(a - b)` is bounded, then `a - b + log d` is bounded. -/
theorem close_of_bdd {a b d : Fin 3 → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : a 0 + a 1 + a 2 = 0)
    (hb : b 0 + b 1 + b 2 = 0) (hd : d 0 * d 1 * d 2 = 1)
    (h : ∀ i, |mat ((ex b)⁻¹ * dgm d * ex a) i i| ≤ B) (i : Fin 3) :
    |a i - b i + Real.log (d i)| ≤ 2 * B := by
  have hb' : (-b) 0 + (-b) 1 + (-b) 2 = 0 := by simp only [Pi.neg_apply]; linarith
  have hd0 : ∀ i, d i ≠ 0 := fun i e => by
    fin_cases i <;> simp at e <;> simp [e] at hd
  have key : ∀ i, a i - b i + Real.log (d i) ≤ B := fun i => by
    have := h i
    rw [ex_inv hb, mat_mul, mat_mul, mat_ex hb', mat_ex ha, mat_dgm hd, diagonal_mul_diagonal,
      diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
    have e : |Real.exp ((-b) i) * d i * Real.exp (a i)| =
        Real.exp (a i - b i + Real.log (d i)) := by
      rw [Real.exp_add, Real.exp_log_eq_abs (hd0 i), sub_eq_add_neg, Real.exp_add]
      simp only [abs_mul, abs_of_pos (Real.exp_pos _), Pi.neg_apply]; ring
    rw [e] at this
    linarith [Real.add_one_le_exp (a i - b i + Real.log (d i))]
  have hs : Real.log (d 0) + Real.log (d 1) + Real.log (d 2) = 0 := by
    rw [← Real.log_mul (hd0 0) (hd0 1), ← Real.log_mul (mul_ne_zero (hd0 0) (hd0 1)) (hd0 2), hd,
      Real.log_one]
  exact abs_le_of_sum (x := fun i => a i - b i + Real.log (d i)) (by linarith) key hB i

/-! ### The count -/

variable {Z : Setup}

theorem elt_comm {g m : Z.Gamma} (h : g * m = m * g) : Z.elt g * Z.elt m = Z.elt m * Z.elt g :=
  congrArg (fun n : Z.Gamma => Z.elt n) h

theorem orbCount_main (Z : Setup) : OrbCount Z := by
  classical
  obtain ⟨C₀, C, B, K⟩ := exists_consts Z
  obtain ⟨c₀, hc₀, hsep⟩ := exists_sep (2 * B) (by have := K.B0; linarith)
  refine ⟨C, c₀, hc₀, ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with X hX g b c hreg hch L _ _ t h3 ht
  have ht' : cub (b : L) c ((-1 : ℤ) : L) t = 0 := by simpa using ht
  obtain ⟨r, s, hno, hr, hroot, hp, hs, hs3, hrs⟩ := exists_slots hX hreg
  let E := Emb.ofRoots h3 hno ht' r hr hroot
  have hE : (fun i => E.σ i t) = r := funext (Emb.ofRoots_apply h3 hno ht' r hr hroot)
  obtain ⟨e1, e2, -⟩ := E.coeffs hno ht'
  rw [Emb.tr, congrFun hE 0, congrFun hE 1, congrFun hE 2] at e1
  rw [Emb.md, congrFun hE 0, congrFun hE 1, congrFun hE 2] at e2
  obtain ⟨h, hh⟩ := exists_frame_of_hasChar hch hr e1 e2 hp
  have hx : Polynomial.aeval (Z.elt g) (pol b c (-1)) = 0 := by
    obtain ⟨f1, f2, f3⟩ := hasChar_iff.1 hch
    have : pol b c (-1) = chi (Z.elt g) := by
      rw [chi, ← f2, show trd (Z.elt g) = -b by linarith, show nrdQ (Z.elt g) = 1 by linarith]
      change cubPoly _ _ _ = _
      rw [cubPoly_eq]; simp
    rw [this, aeval_chi]
  obtain ⟨f, hf⟩ := exists_embD h3 hno ht' hx
  have hall := inFr_all E hno ht' f (h := h) (by rw [hf, hE]; exact hh)
  have hg : toSL Z g * h = h * dgm r := hh.eq hp
  obtain ⟨P, hP, hPs⟩ := hsep L h3
  let y : logSpace L → SL3 ℝ := fun p => h * ex (co E p)
  choose k hk using fun p : logSpace L => K.cob (y p)
  let cc : logSpace L → SL3 ℝ := fun p => toSL Z (k p) * y p
  have hy : ∀ p, toSL Z g * y p = y p * dgm r := fun p => by
    simp only [y]
    rw [← mul_assoc, hg, mul_assoc, ex_comm (co_sum E p) hp, mul_assoc]
  refine ⟨P.image fun p => k p * g * (k p)⁻¹, ?_, fun x hx => ?_⟩
  · rw [card_image_of_injOn]
    · exact hP
    intro p hp' q hq' heq
    let m := (k q)⁻¹ * k p
    have hm : g * m = m * g := by
      have : (k p) * g * (k p)⁻¹ = k q * g * (k q)⁻¹ := heq
      calc g * m = (k q)⁻¹ * (k q * g * (k q)⁻¹) * k p := by simp only [m]; group
        _ = m * g := by rw [← this]; simp only [m]; group
    obtain ⟨w, hw⟩ := exists_unit hno ht' f E m (by rw [hf]; exact elt_comm hm)
    let d : Fin 3 → ℝ := fun i => E.σ i (w : L)
    have hd : d 0 * d 1 * d 2 = 1 := by
      change E.nm (w : L) = 1
      rw [E.nm_eq, ← nrdQ_emb f h3, hw, nrdQ_val]; simp
    have hmd : toSL Z m * h = h * dgm d := InFr.eq hd (by
      change InFr h (toR Z (Z.elt m)) d
      rw [← hw]; exact hall _)
    have hdiff : (cc q)⁻¹ * cc p = (ex (co E q))⁻¹ * dgm d * ex (co E p) := by
      calc (cc q)⁻¹ * cc p = (ex (co E q))⁻¹ * h⁻¹ * (toSL Z m * h) * ex (co E p) := by
            simp only [cc, y, m, map_mul, map_inv]; group
        _ = _ := by rw [hmd]; group
    have hcl := close_of_bdd K.B0 (co_sum E p) (co_sum E q) hd
      (fun i => hdiff ▸ K.diff _ _ (hk q) (hk p) i)
    refine hPs p hp' q hq' w⁻¹ fun v => ?_
    obtain ⟨i, hi⟩ := E.pl_surj v.1
    have hext : ∀ z : logSpace L, ext3 z v.1 = z v := fun z => dif_pos v.2
    have hneg : Real.log (E.σ i ((w⁻¹ : (𝓞 L)ˣ) : L)) = -Real.log (d i) := by
      have : ((w⁻¹ : (𝓞 L)ˣ) : L) * (w : L) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel]; simp
      rw [eq_inv_of_mul_eq_one_left this, map_inv₀, Real.log_inv]
    have := hcl i
    rw [← hext p, ← hext q, ← hext (logEmbedding L (Additive.ofMul w⁻¹)), ← hi]
    change |co E p i - co E q i - co E _ i| ≤ _
    rw [co_log, hneg, sub_neg_eq_add]
    exact this
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hx
    refine ⟨⟨k p, rfl⟩, cc p, dgm s * (cc p)⁻¹, (hk p).trans K.le, K.right s _ hs hs3 (hk p), ?_⟩
    symm
    calc cc p * dX X * (dgm s * (cc p)⁻¹) = toSL Z (k p) * (y p * dgm r) * (cc p)⁻¹ := by
          rw [hrs]; simp only [cc, mul_assoc]
      _ = _ := by rw [← hy]; simp only [cc, map_mul, map_inv]; group

end

end CubicKernel.Arith.Ob
