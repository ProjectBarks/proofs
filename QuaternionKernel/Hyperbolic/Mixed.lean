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

public import QuaternionKernel.Hyperbolic.Size

/-!
# From `D ⊗ ℝ` to the product of hyperbolic spaces

`DMix Q = ℍ[mixedSpace k, a, b]` is the archimedean completion of `D`, ramified places
included. `mixToG Q : GMix Q →* GArch Q` is the projection onto the split factors. It is
surjective, and the size `MixBdd` of the coordinates and the displacement in `HArch Q`
control each other.
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open Real NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

noncomputable section

/-! ## Transport of splittings -/

/-- The same splitting for equal parameters. -/
def Spl.congr {F : Type} [Field F] {a b a' b' : F} (σ : Spl a b) (ha : a = a') (hb : b = b') :
    Spl a' b' := ⟨σ.s, σ.t, ha ▸ hb ▸ σ.eq, ha ▸ σ.ha, hb ▸ σ.hb⟩

theorem Spl.congr_equiv {F : Type} [Field F] [CharZero F] {a b a' b' : F} (σ : Spl a b)
    (ha : a = a') (hb : b = b') (g : SL1 a b) (g' : SL1 a' b') (h : ∀ i, qc g.val i = qc g'.val i) :
    (σ.congr ha hb).equiv g' = σ.equiv g := by
  subst ha hb
  obtain rfl : g' = g := SL1.ext (QuaternionAlgebra.ext (h 0).symm (h 1).symm (h 2).symm (h 3).symm)
  rfl

theorem qc_qmap {R R' : Type} [CommRing R] [CommRing R'] {a b : R} (f : R →+* R') (x : Quat a b)
    (i : Fin 4) : qc (qmap f x) i = f (qc x i) := by fin_cases i <;> rfl

/-! ## Projections from the mixed space -/

/-- The projection `k ⊗ ℝ → k_w`. -/
def mixProj {k : Type} [Field k] (w : InfinitePlace k) :
    ∀ c : Bool, (c = true ↔ w.IsReal) → mixedSpace k →+* ArchF c
  | true, h => (Pi.evalRingHom (fun _ => ℝ) ⟨w, h.1 rfl⟩).comp (RingHom.fst _ _)
  | false, h => (Pi.evalRingHom (fun _ => ℂ)
      ⟨w, not_isReal_iff_isComplex.1 fun hr => Bool.false_ne_true (h.2 hr)⟩).comp (RingHom.snd _ _)

theorem toC_mixProj {k : Type} [Field k] (w : InfinitePlace k) :
    ∀ (c : Bool) (h : c = true ↔ w.IsReal) (x : k),
      ArchF.toC c (mixProj w c h (mixedEmbedding k x)) = w.embedding x
  | true, h, x => embedding_of_isReal_apply (h.1 rfl) x
  | false, _, _ => rfl

theorem norm_mixProj {k : Type} [Field k] (w : InfinitePlace k) :
    ∀ (c : Bool) (h : c = true ↔ w.IsReal) (x : mixedSpace k),
      ‖mixProj w c h x‖ = normAtPlace w x
  | true, h, x => (normAtPlace_apply_of_isReal (h.1 rfl) x).symm
  | false, h, x => (normAtPlace_apply_of_isComplex
      (not_isReal_iff_isComplex.1 fun hr => Bool.false_ne_true (h.2 hr)) x).symm

/-- Evaluation of the mixed space in `ℂ`. -/
def mixC {k : Type} [Field k] (w : InfinitePlace k) : mixedSpace k →+* ℂ :=
  open Classical in
  if h : w.IsReal then
    Complex.ofRealHom.comp ((Pi.evalRingHom (fun _ => ℝ) ⟨w, h⟩).comp (RingHom.fst _ _))
  else (Pi.evalRingHom (fun _ => ℂ) ⟨w, not_isReal_iff_isComplex.1 h⟩).comp (RingHom.snd _ _)

/-- The element of the mixed space with given components. -/
def mixMk {k : Type} [Field k] (f : InfinitePlace k → ℂ) : mixedSpace k :=
  (fun w => (f w.1).re, fun w => f w.1)

theorem mixC_real {k : Type} [Field k] {w : InfinitePlace k} (h : w.IsReal) (x : mixedSpace k) :
    mixC w x = (x.1 ⟨w, h⟩ : ℂ) := by rw [mixC, dite_eq_left h]; rfl

theorem mixC_complex {k : Type} [Field k] {w : InfinitePlace k} (h : w.IsComplex)
    (x : mixedSpace k) : mixC w x = x.2 ⟨w, h⟩ := by
  rw [mixC, dite_eq_right (not_isReal_iff_isComplex.2 h)]; rfl

theorem toC_mixProj' {k : Type} [Field k] (w : InfinitePlace k) :
    ∀ (c : Bool) (h : c = true ↔ w.IsReal) (x : mixedSpace k),
      ArchF.toC c (mixProj w c h x) = mixC w x
  | true, h, x => (mixC_real (h.1 rfl) x).symm
  | false, h, x => (mixC_complex
      (not_isReal_iff_isComplex.1 fun hr => Bool.false_ne_true (h.2 hr)) x).symm

theorem mixC_mixMk {k : Type} [Field k] (f : InfinitePlace k → ℂ) (w : InfinitePlace k)
    (hf : w.IsReal → (f w).im = 0) : mixC w (mixMk f) = f w := by
  rcases isReal_or_isComplex w with h | h
  · rw [mixC_real h]; exact Complex.ext rfl (hf h).symm
  · rw [mixC_complex h]; rfl

theorem mix_ext {k : Type} [Field k] {x y : mixedSpace k} (h : ∀ w, mixC w x = mixC w y) :
    x = y := by
  ext w
  · have := h w.1
    rwa [mixC_real w.2, mixC_real w.2, Complex.ofReal_inj] at this
  · have := h w.1
    rwa [mixC_complex w.2, mixC_complex w.2] at this

theorem norm_mixC {k : Type} [Field k] (w : InfinitePlace k) (x : mixedSpace k) :
    ‖mixC w x‖ = normAtPlace w x := by
  rcases isReal_or_isComplex w with h | h
  · rw [mixC_real h, normAtPlace_apply_of_isReal h, Complex.norm_real]
  · rw [mixC_complex h, normAtPlace_apply_of_isComplex h]

theorem mixC_emb {k : Type} [Field k] (w : InfinitePlace k) (x : k) :
    mixC w (mixedEmbedding k x) = w.embedding x := by
  rcases isReal_or_isComplex w with h | h
  · rw [mixC_real h]; exact embedding_of_isReal_apply h x
  · rw [mixC_complex h]; rfl

theorem ArchF.toC_injective : ∀ b : Bool, Function.Injective (ArchF.toC b)
  | true => Complex.ofReal_injective
  | false => Function.injective_id

theorem ArchF.im_toC : ∀ (b : Bool) (x : ArchF b), b = true → (ArchF.toC b x).im = 0
  | true, _, _ => rfl
  | false, _, h => absurd h Bool.false_ne_true

/-- Bound for the coordinates of a product of quaternions. -/
theorem norm_qc_mul_le {𝕜 : Type} [NormedField 𝕜] {a b : 𝕜} (x y : Quat a b) {M N : ℝ}
    (hx : ∀ i, ‖qc x i‖ ≤ M) (hy : ∀ i, ‖qc y i‖ ≤ N) (i : Fin 4) :
    ‖qc (x * y) i‖ ≤ (1 + ‖a‖) * (1 + ‖b‖) * (4 * (M * N)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hx 0)
  have hN : 0 ≤ N := (norm_nonneg _).trans (hy 0)
  set C := (1 + ‖a‖) * (1 + ‖b‖) with hC
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have c1 : 1 ≤ C := by nlinarith
  have ca : ‖a‖ ≤ C := by nlinarith
  have cb : ‖b‖ ≤ C := by nlinarith
  have cab : ‖a * b‖ ≤ C := by rw [norm_mul]; nlinarith
  have t : ∀ (c : 𝕜) (i j : Fin 4), ‖c‖ ≤ C → ‖c * qc x i * qc y j‖ ≤ C * (M * N) :=
    fun c i j hc => by
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul hc (mul_le_mul (hx i) (hy j) (norm_nonneg _) hM) (by positivity)
        (zero_le_one.trans c1)
  have t' : ∀ i j : Fin 4, ‖qc x i * qc y j‖ ≤ C * (M * N) := fun i j => by
    simpa using t 1 i j (by simpa using c1)
  have ad : ∀ {u v : 𝕜} {p q : ℝ}, ‖u‖ ≤ p → ‖v‖ ≤ q → ‖u + v‖ ≤ p + q := fun h h' =>
    (norm_add_le _ _).trans (add_le_add h h')
  have su : ∀ {u v : 𝕜} {p q : ℝ}, ‖u‖ ≤ p → ‖v‖ ≤ q → ‖u - v‖ ≤ p + q := fun h h' =>
    (norm_sub_le _ _).trans (add_le_add h h')
  rw [show C * (4 * (M * N)) = C * (M * N) + C * (M * N) + C * (M * N) + C * (M * N) by ring]
  fin_cases i
  · refine le_trans (le_of_eq (congrArg norm ?_))
      (su (ad (ad (t' 0 0) (t a 1 1 ca)) (t b 2 2 cb)) (t (a * b) 3 3 cab))
    change (x * y).re = x.re * y.re + a * x.imI * y.imI + b * x.imJ * y.imJ - a * b * x.imK * y.imK
    simp
  · refine le_trans (le_of_eq (congrArg norm ?_))
      (ad (su (ad (t' 0 1) (t' 1 0)) (t b 2 3 cb)) (t b 3 2 cb))
    change (x * y).imI = x.re * y.imI + x.imI * y.re - b * x.imJ * y.imK + b * x.imK * y.imJ
    simp
  · refine le_trans (le_of_eq (congrArg norm ?_))
      (su (ad (ad (t' 0 2) (t a 1 3 ca)) (t' 2 0)) (t a 3 1 ca))
    change (x * y).imJ = x.re * y.imJ + a * x.imI * y.imK + x.imJ * y.re - a * x.imK * y.imI
    simp
  · refine le_trans (le_of_eq (congrArg norm ?_))
      (ad (su (ad (t' 0 3) (t' 1 2)) (t' 2 1)) (t' 3 0))
    change (x * y).imK = x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re
    simp

/-! ## The projection onto the split factors -/

variable (Q : Alg)

/-- `D ⊗ ℝ`. -/
abbrev DMix : Type := Quat (mixedEmbedding Q.k Q.a) (mixedEmbedding Q.k Q.b)

/-- `SL₁(D ⊗ ℝ)`. -/
abbrev GMix : Type := SL1 (mixedEmbedding Q.k Q.a) (mixedEmbedding Q.k Q.b)

/-- `D → D ⊗ ℝ`. -/
abbrev toDMix : Q.D →+* DMix Q := qmap (mixedEmbedding Q.k)

/-- `G(k) → SL₁(D ⊗ ℝ)`. -/
abbrev toGMix : Q.G →* GMix Q := SL1.map (mixedEmbedding Q.k)

/-- All coordinates of `x` are at most `M` at all archimedean places. -/
def MixBdd (x : DMix Q) (M : ℝ) : Prop := ∀ (w : InfinitePlace Q.k) (i : Fin 4),
  normAtPlace w (qc x i) ≤ M

/-- The projection `k ⊗ ℝ → k_w`. -/
abbrev archProj (w : Q.Inf) : mixedSpace Q.k →+* ArchF (archB Q w) :=
  mixProj w.1 _ (archB_eq_true Q)

theorem archProj_emb (w : Q.Inf) (x : Q.k) : archProj Q w (mixedEmbedding Q.k x) = archEmb Q w x :=
  ArchF.toC_injective _ ((toC_mixProj _ _ _ x).trans (toC_archEmb Q w x).symm)

/-- The splitting of the projected algebra. -/
def mixSpl (w : Q.Inf) : Spl (archProj Q w (mixedEmbedding Q.k Q.a))
    (archProj Q w (mixedEmbedding Q.k Q.b)) :=
  (archPlace Q w).spl.congr (archProj_emb Q w _).symm (archProj_emb Q w _).symm

/-- The projection `SL₁(D ⊗ ℝ) → G_inf`. -/
def mixToG : GMix Q →* GArch Q where
  toFun g w := (mixSpl Q w).equiv (SL1.map (archProj Q w) g)
  map_one' := funext fun w => by simp
  map_mul' g h := funext fun w => by simp

variable {Q}

@[simp] theorem mixToG_toGMix (g : Q.G) : mixToG Q (toGMix Q g) = toGArch Q g :=
  funext fun w => (archPlace Q w).spl.congr_equiv _ _ _ _ fun i => by
    change qc (qmap _ g.val) i = qc (qmap _ (qmap _ g.val)) i
    rw [qc_qmap, qc_qmap, qc_qmap, archProj_emb]

theorem MixBdd.mono {x : DMix Q} {M N : ℝ} (h : MixBdd Q x M) (hMN : M ≤ N) : MixBdd Q x N :=
  fun w i => (h w i).trans hMN

theorem MixBdd.star' {x : DMix Q} {M : ℝ} (h : MixBdd Q x M) : MixBdd Q (star x) M := fun w i => by
  fin_cases i
  · change normAtPlace w (star x).re ≤ M
    simpa [qc] using h w 0
  · change normAtPlace w (-x.imI) ≤ M
    rw [normAtPlace_neg]; exact h w 1
  · change normAtPlace w (-x.imJ) ≤ M
    rw [normAtPlace_neg]; exact h w 2
  · change normAtPlace w (-x.imK) ≤ M
    rw [normAtPlace_neg]; exact h w 3

theorem exists_mixBdd (x : DMix Q) : ∃ M, MixBdd Q x M :=
  ⟨∑ w, ∑ i, normAtPlace w (qc x i), fun w i =>
    (Finset.single_le_sum (f := fun i => normAtPlace w (qc x i))
      (fun _ _ => normAtPlace_nonneg _ _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun w => ∑ i, normAtPlace w (qc x i))
      (fun _ _ => Finset.sum_nonneg fun _ _ => normAtPlace_nonneg _ _) (Finset.mem_univ w))⟩

/-- Surjectivity of the projection. -/
theorem mixToG_surjective : Function.Surjective (mixToG Q) := by
  classical
  intro g
  let y := fun w : Q.Inf => (mixSpl Q w).equiv.symm (g w)
  let f : Fin 4 → InfinitePlace Q.k → ℂ := fun i w =>
    if h : Q.Om w then (if i = 0 then 1 else 0) else ArchF.toC _ (qc (y ⟨w, h⟩).val i)
  let x : DMix Q := qmk fun i => mixMk (f i)
  have hx : ∀ (w : Q.Inf) i, archProj Q w (qc x i) = qc (y w).val i := fun w i => by
    apply ArchF.toC_injective
    rw [toC_mixProj', qc_qmk, mixC_mixMk]
    · simp [f, w.2]
    · intro hr; simp only [f, dite_eq_right w.2]; exact ArchF.im_toC _ _ ((archB_eq_true Q).2 hr)
  have hn : nrd x = 1 := mix_ext fun w => by
    rw [map_one]
    by_cases h : Q.Om w
    · have e : ∀ i, mixC w (qc x i) = if i = 0 then 1 else 0 := fun i => by
        rw [qc_qmk, mixC_mixMk]
        · simp [f, h]
        · intro _; simp only [f, dite_eq_left h]; split_ifs <;> rfl
      have e0 : mixC w x.re = 1 := e 0
      have e1 : mixC w x.imI = 0 := e 1
      have e2 : mixC w x.imJ = 0 := e 2
      have e3 : mixC w x.imK = 0 := e 3
      simp [nrd, e0, e1, e2, e3]
    · rw [← toC_mixProj' w _ (archB_eq_true Q (w := ⟨w, h⟩)), ← nrd_qmap]
      have : qmap (archProj Q ⟨w, h⟩) x = (y ⟨w, h⟩).val :=
        QuaternionAlgebra.ext (hx ⟨w, h⟩ 0) (hx ⟨w, h⟩ 1) (hx ⟨w, h⟩ 2) (hx ⟨w, h⟩ 3)
      rw [this, (y _).norm_eq, map_one]
  refine ⟨⟨x, hn⟩, funext fun w => ?_⟩
  change (mixSpl Q w).equiv _ = g w
  rw [← (mixSpl Q w).equiv.apply_symm_apply (g w)]
  congr 1
  exact SL1.ext (QuaternionAlgebra.ext (hx w 0) (hx w 1) (hx w 2) (hx w 3))

/-- A lift of an element of `G_inf` to `SL₁(D ⊗ ℝ)`. -/
def mixLift (g : GArch Q) : GMix Q := (mixToG_surjective g).choose

@[simp] theorem mixToG_mixLift (g : GArch Q) : mixToG Q (mixLift g) = g :=
  (mixToG_surjective g).choose_spec

/-! ## Comparison of sizes -/

theorem dist_o_pt_hInf {ι : Type} [Fintype ι] {A : ι → Bool} (g : GInf A) {r : ℝ} (hr : 0 ≤ r) :
    dist HInf.o (HInf.pt g) ≤ r ↔ ∀ w, disp (g w) ≤ r := by
  simp [dist_pi_le_iff hr, HInf.o, HInf.pt]

theorem disp_le_dist_o_pt {ι : Type} [Fintype ι] {A : ι → Bool} (g : GInf A) (w : ι) :
    disp (g w) ≤ dist HInf.o (HInf.pt g) := by
  rw [← Hyp.dist_o_pt]; exact dist_le_pi_dist (HInf.o : HInf A) (HInf.pt g) w

theorem exists_common_bound {ι : Type} [Finite ι] {P : ι → ℝ → Prop}
    (hmono : ∀ i r s, r ≤ s → P i r → P i s) (h : ∀ i, ∃ r, P i r) : ∃ r, 0 ≤ r ∧ ∀ i, P i r := by
  choose r hr using h
  obtain ⟨M, hM⟩ := (Set.finite_range r).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun i => hmono i _ _
    ((hM ⟨i, rfl⟩).trans (le_max_left _ _)) (hr i)⟩

variable (Q)

/-- Bounded size gives bounded displacement. -/
theorem exists_dist_le_of_mixBdd (M : ℝ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ g : GMix Q,
    MixBdd Q g.val M → dist HInf.o (HInf.pt (mixToG Q g)) ≤ R := by
  obtain ⟨R, hR, H⟩ := exists_common_bound
    (P := fun (w : Q.Inf) R => ∀ g : GMix Q, MixBdd Q g.val M → disp (mixToG Q g w) ≤ R)
    (fun _ _ _ hrs h g hg => (h g hg).trans hrs) fun w => by
      obtain ⟨R, hR⟩ := (mixSpl Q w).exists_disp_le M
      refine ⟨R, fun g hg => hR _ fun i => ?_⟩
      change ‖qc (qmap _ g.val) i‖ ≤ M
      rw [qc_qmap, norm_mixProj]
      exact hg w.1 i
  exact ⟨R, hR, fun g hg => (dist_o_pt_hInf _ hR).2 fun w => H w g hg⟩

/-- At a ramified place the coordinates are bounded in terms of the reduced norm. -/
theorem exists_le_of_om {w : InfinitePlace Q.k} (hw : Q.Om w) (N : ℝ) :
    ∃ M : ℝ, ∀ x : DMix Q, normAtPlace w (nrd x) ≤ N → ∀ i, normAtPlace w (qc x i) ≤ M := by
  obtain ⟨hr, ha, hb⟩ := hw
  set A := -(embedding_of_isReal hr Q.a) with hA
  set B := -(embedding_of_isReal hr Q.b) with hB
  have hA0 : 0 < A := neg_pos.2 ha
  have hB0 : 0 < B := neg_pos.2 hb
  set c := min (min 1 A) (min B (A * B)) with hc
  have hc0 : 0 < c := lt_min (lt_min one_pos hA0) (lt_min hB0 (mul_pos hA0 hB0))
  have c0 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have c1 : c ≤ A := (min_le_left _ _).trans (min_le_right _ _)
  have c2 : c ≤ B := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : c ≤ A * B := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨1 + |N| / c, fun x hx i => ?_⟩
  let p : mixedSpace Q.k → ℝ := fun z => z.1 ⟨w, hr⟩
  have key : p x.re ^ 2 + A * p x.imI ^ 2 + B * p x.imJ ^ 2 + A * B * p x.imK ^ 2 = p (nrd x) := by
    simp only [p, nrd, hA, hB, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Prod.fst_add, Prod.fst_sub, Prod.fst_mul, Prod.pow_fst, mixedEmbedding_apply_isReal]
    ring
  rw [normAtPlace_apply_of_isReal hr] at hx ⊢
  have hN : p (nrd x) ≤ |N| := (le_abs_self _).trans (hx.trans (le_abs_self _))
  have t0 := sq_nonneg (p x.re)
  have t1 := mul_nonneg hA0.le (sq_nonneg (p x.imI))
  have t2 := mul_nonneg hB0.le (sq_nonneg (p x.imJ))
  have t3 := mul_nonneg (mul_pos hA0 hB0).le (sq_nonneg (p x.imK))
  have fin : ∀ t d : ℝ, c ≤ d → d * t ^ 2 ≤ p (nrd x) → ‖t‖ ≤ 1 + |N| / c := fun t d hd ht => by
    have h1 : t ^ 2 ≤ |N| / c := by
      rw [le_div_iff₀ hc0, mul_comm]
      exact ((mul_le_mul_of_nonneg_right hd (sq_nonneg t)).trans ht).trans hN
    rw [Real.norm_eq_abs, ← sq_abs] at *
    nlinarith [abs_nonneg t, sq_nonneg (|t| - 1)]
  fin_cases i
  · exact fin (p x.re) 1 c0 (by linarith)
  · exact fin (p x.imI) A c1 (by linarith)
  · exact fin (p x.imJ) B c2 (by linarith)
  · exact fin (p x.imK) (A * B) c3 (by linarith)

/-- Bounded displacement gives bounded size. -/
theorem exists_mixBdd_of_dist (R : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ g : GMix Q,
    dist HInf.o (HInf.pt (mixToG Q g)) ≤ R → MixBdd Q g.val M := by
  obtain ⟨M, hM, H⟩ := exists_common_bound
    (P := fun (w : InfinitePlace Q.k) M => ∀ g : GMix Q,
      dist HInf.o (HInf.pt (mixToG Q g)) ≤ R → ∀ i, normAtPlace w (qc g.val i) ≤ M)
    (fun _ _ _ hrs h g hg i => (h g hg i).trans hrs) fun w => by
      by_cases hw : Q.Om w
      · obtain ⟨M, hM⟩ := exists_le_of_om Q hw 1
        exact ⟨M, fun g _ => hM g.val (by rw [g.norm_eq, map_one])⟩
      · obtain ⟨M, hM⟩ := (mixSpl Q ⟨w, hw⟩).exists_qc_le R
        refine ⟨M, fun g hg i => ?_⟩
        have h1 : disp ((mixSpl Q ⟨w, hw⟩).equiv (SL1.map (archProj Q ⟨w, hw⟩) g)) ≤ R :=
          (disp_le_dist_o_pt (mixToG Q g) ⟨w, hw⟩).trans hg
        have := hM _ h1 i
        change ‖qc (qmap _ g.val) i‖ ≤ M at this
        rwa [qc_qmap, norm_mixProj] at this
  exact ⟨M, hM, fun g hg w => H w g hg⟩

/-- Products of elements of bounded size have bounded size. -/
theorem exists_mixBdd_mul (M N : ℝ) : ∃ C : ℝ, ∀ x y : DMix Q,
    MixBdd Q x M → MixBdd Q y N → MixBdd Q (x * y) C := by
  obtain ⟨C, -, H⟩ := exists_common_bound
    (P := fun (w : InfinitePlace Q.k) C => ∀ x y : DMix Q, MixBdd Q x M → MixBdd Q y N →
      ∀ i, normAtPlace w (qc (x * y) i) ≤ C)
    (fun _ _ _ hrs h x y hx hy i => (h x y hx hy i).trans hrs) fun w => by
      refine ⟨(1 + ‖mixC w (mixedEmbedding Q.k Q.a)‖) * (1 + ‖mixC w (mixedEmbedding Q.k Q.b)‖) *
        (4 * (M * N)), fun x y hx hy i => ?_⟩
      have := norm_qc_mul_le (qmap (mixC w) x) (qmap (mixC w) y) (M := M) (N := N)
        (fun i => by rw [qc_qmap, norm_mixC]; exact hx w i)
        (fun i => by rw [qc_qmap, norm_mixC]; exact hy w i) i
      rwa [← map_mul, qc_qmap, norm_mixC] at this
  exact ⟨C, fun x y hx hy w => H w x y hx hy⟩

/-- If `g⁻¹ r` is bounded for a fixed `r ≠ 0`, then `g` has bounded displacement. -/
theorem exists_dist_le_of_mixBdd_mul {r : Q.D} (hr : r ≠ 0) (M : ℝ) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ g : GMix Q, MixBdd Q (star g.val * toDMix Q r) M →
      dist HInf.o (HInf.pt (mixToG Q g)) ≤ R := by
  have hn : nrd r ≠ 0 := fun h => hr (Q.aniso r h)
  let r' : Q.D := (nrd r)⁻¹ • star r
  have hrr : r * r' = 1 := by
    have : r * star r = algebraMap Q.k _ (nrd r) := by
      simpa using star_mul_self (star r)
    rw [mul_smul_comm, this, _root_.Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hn,
      one_smul]
  obtain ⟨N, hN⟩ := exists_mixBdd (toDMix Q r')
  obtain ⟨C, hC⟩ := exists_mixBdd_mul Q M N
  obtain ⟨R, hR, H⟩ := exists_dist_le_of_mixBdd Q C
  refine ⟨R, hR, fun g hg => ?_⟩
  have := hC _ _ hg hN
  rw [mul_assoc, ← map_mul, hrr, map_one, mul_one] at this
  exact H g (by simpa using this.star')

end

end QuaternionKernel.Hyperbolic
