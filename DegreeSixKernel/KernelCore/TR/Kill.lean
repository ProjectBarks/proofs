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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.TR.Core
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! Homomorphisms near `1` kill norms from a compositum. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace KernelCore.TR

open TensorProduct KernelCore.DT KernelCore.DT.Flt Module

noncomputable section
variable {k K D : Type} [Field k] [Field K] [Algebra k K] [DivisionRing D] [Algebra k D]
  {f n : ℕ} {G : Flt K} {F : Flt D}

/-! ### Auxiliary facts on filtrations -/

/-- The pullback of a filtration along an embedding of a field. -/
def pull {L : Type} [Field L] (F : Flt D) (j : L →+* D) (m : ℕ) (hm : F.π = m) : Flt L where
  sm a x := F.sm a (j x)
  mono := F.mono
  zero a := by rw [map_zero]; exact F.zero a
  one := by rw [map_one]; exact F.one
  add hx hy := by rw [map_add]; exact F.add hx hy
  neg hx := by rw [map_neg]; exact F.neg hx
  mul hx hy := by rw [map_mul]; exact F.mul hx hy
  inv {x} hx := by
    rw [map_sub, map_one] at hx
    obtain ⟨h0, h1⟩ := F.inv hx
    exact ⟨fun h ↦ h0 (by rw [h, map_zero]), by rwa [map_inv₀]⟩
  π := m
  π_ne h := F.π_ne (by rw [hm, ← map_natCast j, h, map_zero])
  π_comm _ := Commute.all _ _
  π_sm := by rw [map_natCast, ← hm]; exact F.π_sm
  π_sat h := F.π_sat (by rwa [map_mul, map_natCast, ← hm] at h)
  bd x := (F.bd (j x)).imp fun b hb ↦ by rwa [map_mul, map_pow, map_natCast, ← hm]

theorem nr_pull {L : Type} [Field L] {j : L →+* D} {m : ℕ} {hm : F.π = m} {a : ℕ} {x : L} :
    (pull F j m hm).nr a x ↔ F.nr a (j x) := by
  change F.sm a (j (x - 1)) ↔ _; rw [map_sub, map_one]; rfl

theorem mnr_pull {L : Type} [Field L] {j : L →+* D} {m : ℕ} {hm : F.π = m} {a : ℕ}
    {X : Mx f L} (h : F.mnr a (X.map j)) : (pull F j m hm).mnr a X := fun s t ↦ by
  have : (X - 1).map j = X.map j - 1 := by
    rw [Matrix.map_sub _ (map_sub j), Matrix.map_one _ (map_zero j) (map_one j)]
  change F.sm _ (((X - 1).map j) s t); rw [this]; exact h s t

/-- The value of a homomorphism on the image of a matrix over a subfield. -/
theorem det_map {L : Type} [Field L] {Q : Type} [CommGroup Q] (H : Hom F Q) {j : L →+* D}
    {m : ℕ} (hm : F.π = m) {a : ℕ} {X : Mx f L} (h : F.mnr a (X.map j)) :
    H.det (X.map j) = H.φ (j X.det) := by
  rw [Hom.det, map_piv, piv_eq_det (mnr_pull (hm := hm) h)]

theorem Cont.mat {E A : Type} [Field E] [Algebra k E] [DivisionRing A] [Algebra k A]
    {GE : Flt E} {FA : Flt A} (h : Cont k GE FA) (φ : E →ₗ[k] Mx n A) :
    ∃ c, ∀ a z, GE.nr (a + 1 + c) z → FA.mnr a (φ z - φ 1 + 1) := by
  choose c hc using fun p : Fin n × Fin n ↦ h ((Matrix.entryLinearMap k A p.1 p.2).comp φ)
  refine ⟨Finset.univ.sup c, fun a z hz s t ↦ ?_⟩
  rw [add_sub_cancel_right, ← map_sub]
  exact hc (s, t) (a + 1) _ (GE.mono (by
    have := Finset.le_sup (f := c) (Finset.mem_univ (s, t)); omega) hz)

open Classical in
/-- A multiplicative map with values in a field, as a homomorphism near `1`. -/
def homU (ν : D →* k) (hν : ∀ x, x ≠ 0 → ν x ≠ 0) : Hom F kˣ where
  φ x := if h : ν x = 0 then 1 else Units.mk0 _ h
  k₀ := 0
  mul {x y} hx hy := by
    have h1 := hν x (F.ne hx)
    have h2 := hν y (F.ne hy)
    simp [h1, h2]

theorem coe_homU {ν : D →* k} {hν : ∀ x, x ≠ 0 → ν x ≠ 0} {x : D} (hx : x ≠ 0) :
    ((homU (F := F) ν hν).φ x : k) = ν x := by simp [homU, hν x hx]

/-! ### The norm of the determinant -/

theorem rep_scalar (b : Basis (Fin f) k K) (c : K) :
    rep b (algebraMap K (K ⊗[k] D) c) = (Algebra.leftMulMatrix b c).map (algebraMap k D) := by
  rw [Algebra.TensorProduct.algebraMap_apply, rep_tmul, map_one, mul_one]; rfl

theorem det_scalar (e : K ⊗[k] D ≃ₐ[K] Mx (n + 1) K) (c : K) :
    (e (algebraMap K (K ⊗[k] D) c)).det = c ^ (n + 1) := by
  rw [AlgEquiv.commutes, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]; simp

theorem Cont.mat' {E A : Type} [Field E] [Algebra k E] [DivisionRing A] [Algebra k A]
    {GE : Flt E} {FA : Flt A} (h : Cont k GE FA) (φ : E →ₗ[k] Mx n A) (h1 : φ 1 = 1) :
    ∃ c, ∀ a z, GE.nr (a + 1 + c) z → FA.mnr a (φ z) :=
  (h.mat φ).imp fun _ h a z hz ↦ by simpa [h1] using h a z hz

/-- The reduced norm, transferred, agrees with the norm of `K` up to `(n+1)`-st roots. -/
theorem exists_norm_pow (hc : Cont k G F) (hc' : Cont k G G) (m : ℕ) (hm : F.π = m)
    (b : Basis (Fin f) k K) (e : K ⊗[k] D ≃ₐ[K] Mx (n + 1) K) (ν : D →* k)
    (hν : ∀ x, x ≠ 0 → ν x ≠ 0) (hν' : ∀ a, ν (algebraMap k D a) = a ^ (n + 1))
    (θ : Hom G kˣ) (j : ℕ) (hj : θ.k₀ ≤ j) (hθ : ∀ w, G.mnr j (e w) →
      G.nr (j + 1) (e w).det ∧ (homU (F := F) ν hν).det (rep b w) = θ.φ (e w).det) :
    ∃ j', ∀ c, G.nr j' c → ((θ.φ c : k)) ^ (n + 1) = Algebra.norm k c ^ (n + 1) := by
  let ι : K →ₗ[k] K ⊗[k] D := (Algebra.linearMap K (K ⊗[k] D)).restrictScalars k
  obtain ⟨c₁, h₁⟩ := hc'.mat' ((e.toLinearMap.restrictScalars k).comp ι) (map_one e)
  obtain ⟨c₂, h₂⟩ := hc.mat' ((rep b).toLinearMap.comp ι) (map_one (rep b))
  refine ⟨j + 1 + c₁ + c₂, fun c hc ↦ ?_⟩
  have h3 := (hθ _ (h₁ j c (G.nr_mono (by omega) hc))).2
  have h4 : F.mnr 0 (rep b (algebraMap K (K ⊗[k] D) c)) := h₂ 0 c (G.nr_mono (by omega) hc)
  change _ = θ.φ (e (algebraMap K _ c)).det at h3
  change (homU ν hν).det (rep b (algebraMap K _ c)) = _ at h3
  rw [det_scalar, (hom_pow θ (G.nr_mono (by omega) hc) _).2, rep_scalar] at h3
  rw [rep_scalar] at h4
  rw [det_map _ hm h4, ← Algebra.norm_eq_matrix_det] at h3
  have h5 : F.nr 1 (algebraMap k D (Algebra.norm k c)) := by
    rw [Algebra.norm_eq_matrix_det b, ← piv_eq_det (mnr_pull (hm := hm) h4), ← map_piv]
    exact h4.piv
  have := congrArg Units.val h3
  rw [coe_homU (F.ne h5), hν', Units.val_pow_eq_pow_val] at this
  exact this.symm

/-! ### Killing norms -/

section Comp
variable {L E : Type} [Field L] [Algebra k L] [Field E] [Algebra L E] [Algebra K E]
  [Algebra k E] [IsScalarTower k L E] [IsScalarTower k K E] [FiniteDimensional L E]

/-- `emb` as a linear map. -/
def embL (b : Basis (Fin f) k K) (bE : Basis (Fin f) L E) (j : L →ₐ[k] D) :
    E →ₗ[k] K ⊗[k] D where
  toFun := emb b bE j
  map_add' x y := by simp [emb, tmul_add, Finset.sum_add_distrib]
  map_smul' q x := by
    simp only [emb, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← algebraMap_smul L q x, map_smul, Finsupp.smul_apply, algebraMap_smul, map_smul,
      tmul_smul]

theorem det_emb (b : Basis (Fin f) k K) (bE : Basis (Fin f) L E)
    (hb : ∀ i, bE i = algebraMap K E (b i)) (j : L →ₐ[k] D) {Q : Type} [CommGroup Q]
    (H : Hom F Q) {m : ℕ} (hm : F.π = m) {a : ℕ} {z : E}
    (h : F.mnr a (rep b (emb b bE j z))) : H.det (rep b (emb b bE j z)) = H.φ (j (Algebra.norm L z)) := by
  rw [rep_emb b bE hb] at h ⊢
  rw [Algebra.norm_eq_matrix_det bE]
  exact det_map H (j := j.toRingHom) hm h

end Comp

/-- A homomorphism near `1` kills every element of norm one that is the norm of a sufficiently
deep element of a compositum. -/
theorem exists_kill {Q : Type} [CommGroup Q] (hc : Cont k G F) (hc' : Cont k G G) (m : ℕ)
    (hm : F.π = m) (hodd : ∃ c, ∀ γ, G.nr c γ → Algebra.norm k γ ^ (n + 1) = 1 → Algebra.norm k γ = 1) (b : Basis (Fin f) k K)
    (e : K ⊗[k] D ≃ₐ[K] Mx (n + 1) K) (σ : K ≃ₐ[k] K)
    (hσ : ∀ w, (e (gal σ w)).det = σ (e w).det) (ν : D →* k)
    (hν : ∀ x, x ≠ 0 → ν x ≠ 0) (hν' : ∀ a, ν (algebraMap k D a) = a ^ (n + 1))
    (h90 : ∃ c, ∀ a x, Algebra.norm k x = 1 → G.nr (c + a + 1) x →
      ∃ u, G.nr a u ∧ G.nr a (σ u) ∧ x * σ u = u) (H : Hom F Q)
    {L E : Type} [Field L] [Algebra k L] [Field E] [Algebra L E] [Algebra K E]
    [Algebra k E] [IsScalarTower k L E] [IsScalarTower k K E] [FiniteDimensional L E]
    {GE : Flt E} (hE : Cont k GE F) (hE' : Cont k GE G)
    (hgen : IntermediateField.adjoin L (Set.range (algebraMap K E)) = ⊤) (hf : finrank L E = f)
    (j : L →ₐ[k] D) :
    ∃ a, ∀ z : E, GE.nr a z → ν (j (Algebra.norm L z)) = 1 → H.φ (j (Algebra.norm L z)) = 1 := by
  obtain ⟨θ, j₁, hj₁, h₁, hinv⟩ := exists_factor hc hc' b e σ hσ H
  obtain ⟨θ₂, j₂, hj₂, h₂, -⟩ := exists_factor hc hc' b e σ hσ (homU ν hν)
  obtain ⟨j₃, h₃⟩ := exists_norm_pow hc hc' m hm b e ν hν hν' θ₂ j₂ hj₂ h₂
  obtain ⟨c, h90⟩ := h90
  obtain ⟨j₄, h₄⟩ := hodd
  obtain ⟨bE, hb⟩ := exists_basis b hgen hf
  obtain ⟨c₁, g₁⟩ := hE'.mat' ((e.toLinearMap.restrictScalars k).comp (embL b bE j))
    (show e (emb b bE j 1) = 1 by rw [emb_one b bE hb, map_one])
  obtain ⟨c₂, g₂⟩ := hE.mat' ((rep b).toLinearMap.comp (embL b bE j))
    (show rep b (emb b bE j 1) = 1 by rw [emb_one b bE hb, map_one])
  let J := c + θ.k₀ + 1 + j₁ + j₂ + j₃ + j₄
  refine ⟨J + 1 + c₁ + c₂, fun z hz hd ↦ ?_⟩
  have w1 : G.mnr J (e (emb b bE j z)) := g₁ J z (GE.nr_mono (by omega) hz)
  have w2 : F.mnr 0 (rep b (emb b bE j z)) := g₂ 0 z (GE.nr_mono (by omega) hz)
  obtain ⟨-, e1⟩ := h₁ _ (w1.mono (show j₁ ≤ J by omega))
  obtain ⟨-, e2⟩ := h₂ _ (w1.mono (show j₂ ≤ J by omega))
  have w3 : G.nr (J + 1) (e (emb b bE j z)).det := by rw [← piv_eq_det w1]; exact w1.piv
  have w4 : F.nr 1 (j (Algebra.norm L z)) := by
    rw [rep_emb b bE hb] at w2
    have w2' : F.mnr 0 ((Algebra.leftMulMatrix bE z).map j.toRingHom) := w2
    rw [Algebra.norm_eq_matrix_det bE, ← piv_eq_det (mnr_pull (hm := hm) w2')]
    exact map_piv j.toRingHom _ ▸ w2'.piv
  rw [det_emb b bE hb j H hm w2] at e1
  rw [det_emb b bE hb j _ hm w2] at e2
  set γ := (e (emb b bE j z)).det
  have hγ : Algebra.norm k γ = 1 := by
    have t1 := h₃ γ (G.nr_mono (by omega) w3)
    rw [← e2, coe_homU (F.ne w4), hd, one_pow] at t1
    exact h₄ _ (G.nr_mono (by omega) w3) t1.symm
  obtain ⟨u, hu, hu', hγu⟩ := h90 (θ.k₀ + 1) γ hγ (G.nr_mono (by omega) w3)
  have := congrArg θ.φ hγu
  rw [θ.mul (G.nr_mono (by omega) w3) hu', hinv u hu] at this
  rw [e1]; exact mul_eq_right.1 this

end
end KernelCore.TR
end
