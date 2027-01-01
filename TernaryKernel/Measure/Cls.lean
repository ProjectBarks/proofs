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

public import TernaryKernel.Measure.Cocomp

/-! # Finiteness of classes and discreteness -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib

open CoreLib OrbitLib TernaryKernel Finset
open scoped Matrix

noncomputable section

variable {Z : Setup}

theorem ldp_det {v : Place} {δ : ℕ} {A : M3 (QA (Kv v) δ)} (hA : LDp 0 A) : QDp 0 A.det := by
  let B : M3 (Ov v δ) := Matrix.of fun i j ↦ ⟨A i j, hA i j⟩
  have hB : (Ov v δ).subtype.mapMatrix B = A := rfl
  rw [← hB, ← RingHom.map_det]
  exact B.det.2

/-- A labelling by the elements of a finite set. -/
def lab {α : Type} (S : Finset α) (x : α) : Option S :=
  open Classical in if h : x ∈ S then some ⟨x, h⟩ else none

theorem eq_of_lab {α : Type} {S : Finset α} {x y : α} (hx : x ∈ S) (h : lab S x = lab S y) :
    x = y := by
  unfold lab at h
  rw [dif_pos hx] at h
  split_ifs at h with hy
  exact congrArg Subtype.val (Option.some.inj h)

theorem mem_zbox' {z : Z.K} {C : ℕ} (hz : IsZ z) (h : z.norm ≤ C) : z ∈ zbox Z.δ (C + 1) :=
  mem_zbox Z.pos.1 hz (h.trans (by push_cast; nlinarith))

/-- The quotient `V W⁻¹` of two frames. -/
def quo (D : ℕ) (V W : M3 Z.K) : M3 Z.K := (sc (D : ℚ)⁻¹ : Z.K) • (V * W.adjugate)

theorem smul_quo {D : ℕ} (hD : D ≠ 0) (V W : M3 Z.K) : (D : Z.K) • quo D V W = V * W.adjugate := by
  rw [quo, smul_smul, ← sc_nat, sc, sc, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hD),
    map_one, one_smul]

theorem quo_mul {D : ℕ} (hD : D ≠ 0) (V : M3 Z.K) {W : M3 Z.K} (hW : W.det = D) :
    quo D V W * W = V := by
  rw [quo, Matrix.smul_mul, mul_assoc, Matrix.adjugate_mul, hW, Matrix.mul_smul, mul_one,
    smul_smul, ← sc_nat, sc, sc, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hD), map_one,
    one_smul]

theorem isUnit_nat {D : ℕ} (hD : D ≠ 0) : IsUnit (D : Z.K) := by
  rw [← sc_nat]; exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hD)).map _

theorem smul_map_quo (v : Place) {D : ℕ} (hD : D ≠ 0) (V W : M3 Z.K) :
    (D : Z.Kloc v) • (quo D V W).map (Z.loc v) = V.map (Z.loc v) * (W.map (Z.loc v)).adjugate := by
  rw [← map_natCast (Z.loc v), ← map_smul', smul_quo hD, Matrix.map_mul, map_adj]

/-- `M • X` is integral when `D • X` is and `D ∣ M`. -/
theorem ldp_of_dvd {v : Place} {D M : ℕ} (hM : M ≠ 0) (hDM : D ∣ M) {X : M3 (Z.Kloc v)}
    (h : LDp 0 ((D : Z.Kloc v) • X)) : LDp (-(M.factorization v.prime : ℤ)) X := by
  obtain ⟨m, rfl⟩ := hDM
  refine (ldp_nat_mul hM).1 ?_
  rw [add_neg_cancel, Nat.cast_mul, mul_comm (D : Z.Kloc v), mul_smul]
  exact fun i j ↦ qdp_nat_smul m (h i j)

theorem ldp_quo_out {v : Place} {D M : ℕ} (hD : D ≠ 0) (hM : M ≠ 0) (hDM : D ∣ M)
    {V W : M3 Z.K} (hW : W.det = D) (hW0 : LDp 0 (W.map (Z.loc v)))
    (h : LDp (M.factorization v.prime) (V.map (Z.loc v) - W.map (Z.loc v))) :
    LDp 0 ((quo D V W).map (Z.loc v)) := by
  have e : (D : Z.Kloc v) • ((quo D V W).map (Z.loc v) - 1) =
      (V.map (Z.loc v) - W.map (Z.loc v)) * (W.map (Z.loc v)).adjugate := by
    rw [smul_sub, smul_map_quo v hD, sub_mul, Matrix.mul_adjugate, det_map'', hW, map_natCast]
  obtain ⟨m, rfl⟩ := hDM
  have h1 : LDp 0 ((quo D V W).map (Z.loc v) - 1) := by
    refine (ldp_nat_mul hM).1 ?_
    rw [add_zero, Nat.cast_mul, mul_comm (D : Z.Kloc v), mul_smul, e]
    exact fun i j ↦ qdp_nat_smul m (h.mul0' hW0.adjugate i j)
  simpa using h1.add ldp_one

theorem ldp_quo_in {D : ℕ} (hD : D ≠ 0) {V W : M3 Z.K} {c g : Z.Gloc Z.p}
    (h1 : LDp 0 (mat c⁻¹ * V.map (Z.loc Z.p))) (h2 : LDp 0 (mat g⁻¹ * W.map (Z.loc Z.p))) :
    LDp 0 ((D : Z.Kloc Z.p) • (mat c⁻¹ * ((quo D V W).map (Z.loc Z.p) * mat g))) := by
  have e3 : (W.map (Z.loc Z.p)).adjugate * mat g = (mat g⁻¹ * W.map (Z.loc Z.p)).adjugate := by
    rw [Matrix.adjugate_mul_distrib, ← mat_inv, inv_inv]
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, smul_map_quo _ hD, mul_assoc, e3, ← mul_assoc]
  exact h1.mul0 h2.adjugate

theorem mem_Gam_of {g : Z.G} (h : ∀ w, w ≠ Z.p → LDp 0 ((mat g).map (Z.loc w))) : g ∈ Z.Gam :=
  (Z.mem_Gam g).2 ⟨mint_iff.2 h, mint_iff.2 fun w hw ↦ by
    rw [mat_inv, map_adj]; exact (h w hw).adjugate⟩

theorem ldp_elt (g : Z.Gamma) {w : Place} (hw : w ≠ Z.p) : LDp 0 ((Z.elt g).map (Z.loc w)) :=
  mint_iff.1 ((Z.mem_Gam _).1 g.2).1 w hw

theorem det_frm_eq {u w : Vec Z} {D : ℕ} (h : gq u w = D) : (frm (fm Z) u w).det = D := by
  rw [det_frm, gd_eq_sc, h, sc_nat]

variable (Z) in
/-- **Cocompactness** of `Γ` in `G(ℚ_p)`. -/
theorem exists_cocompact : ∃ k : ℕ, ∀ g : Z.Gloc Z.p, ∃ γ : Z.Gamma,
    LDp (-k) (mat (toP Z γ * g)) := by
  classical
  obtain ⟨C, hC⟩ := exists_pair Z
  choose u w hu hw huC hwC hpos using hC
  have hD : ∀ g, ∃ D : ℕ, gq (u g) (w g) = D := fun g ↦ exists_nat_of_isZ (hpos g).le (by
    rw [← gd_eq_sc, ← det_frm]
    refine isZ_of fun v ↦ ?_
    rw [← det_map'']
    by_cases hv : v = Z.p
    · subst hv
      have := (hu g).inn (hw g)
      rw [← one_mul (Matrix.det _), ← det_mat g⁻¹, ← Matrix.det_mul]
      exact ldp_det this
    · exact ldp_det ((hu g).out (hw g) hv))
  choose D hD using hD
  have hD0 : ∀ g, D g ≠ 0 := fun g h ↦ by have := hpos g; rw [hD g, h] at this; simp at this
  have hnr : ∀ g, nr (u g) * nr (w g) ≤ (C * C : ℕ) := fun g ↦ by
    push_cast; exact mul_le_mul (huC g) (hwC g) (nr_nonneg _) ((nr_nonneg _).trans (huC g))
  have hDC : ∀ g, D g ≤ C * C := fun g ↦ by
    have := norm_nonneg' ((fm Z).h (u g) (w g))
    have : (D g : ℚ) ≤ (C * C : ℕ) := by rw [← hD g]; unfold gq; linarith [hnr g]
    exact_mod_cast this
  set M := (C * C).factorial
  have hM : M ≠ 0 := Nat.factorial_ne_zero _
  have hDM : ∀ g, D g ∣ M := fun g ↦ Nat.dvd_factorial (Nat.pos_of_ne_zero (hD0 g)) (hDC g)
  obtain ⟨α, _, f, hf⟩ := exists_cls (Z := Z) hM
  set W : Z.Gloc Z.p → M3 Z.K := fun g ↦ frm (fm Z) (u g) (w g) with hWdef
  have hdet : ∀ g, (W g).det = D g := fun g ↦ det_frm_eq (hD g)
  let N := zbox Z.δ (C * C + 1)
  let inv : Z.Gloc Z.p → Fin 3 → Z.K := fun g ↦
    ![(fm Z).h (u g) (u g), (fm Z).h (w g) (w g), (fm Z).h (u g) (w g)]
  have hN : ∀ g i, inv g i ∈ N := fun g i ↦ by
    have c2 : ∀ x : Vec Z, nr x ≤ C → ((fm Z).h x x).norm ≤ (C * C : ℕ) := fun x hx ↦
      (norm_h_le x x).trans (by
        push_cast; exact mul_le_mul hx hx (nr_nonneg _) ((nr_nonneg _).trans hx))
    fin_cases i
    exacts [mem_zbox' ((hu g).isZ (hu g)) (c2 _ (huC g)),
      mem_zbox' ((hw g).isZ (hw g)) (c2 _ (hwC g)),
      mem_zbox' ((hu g).isZ (hw g)) ((norm_h_le _ _).trans (hnr g))]
  obtain ⟨T, hT⟩ := exists_finset_of_label (fun _ : Z.Gloc Z.p ↦ True)
    (fun c g ↦ ∃ γ : Z.Gamma, LDp (-(M.factorization Z.p.prime : ℤ)) (mat (c⁻¹ * (toP Z γ * g))))
    (fun g ↦ (fun i ↦ lab N (inv g i), fun t : Fin 3 × Fin 3 ↦ f (W g t.1 t.2)))
    fun c g _ _ e ↦ by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have i0 : (fm Z).h (u c) (u c) = (fm Z).h (u g) (u g) := eq_of_lab (hN c 0) (congrFun e1 0)
      have i1 : (fm Z).h (w c) (w c) = (fm Z).h (w g) (w g) := eq_of_lab (hN c 1) (congrFun e1 1)
      have i2 : (fm Z).h (u c) (w c) = (fm Z).h (u g) (w g) := eq_of_lab (hN c 2) (congrFun e1 2)
      have i3 : (fm Z).h (w c) (u c) = (fm Z).h (w g) (u g) := by rw [← τ_h, i2, τ_h]
      have hgd : gd (fm Z) (u c) (w c) = gd (fm Z) (u g) (w g) := by rw [gd, gd, i0, i1, i2, i3]
      have hSU : (fm Z).InSU (quo (D g) (W c) (W g)) := inSU_of_frm
        (by rw [hdet]; exact isUnit_nat (hD0 g)) (quo_mul (hD0 g) _ (hdet g))
        (by simp only [hWdef, det_frm, hgd]) (by simp only [hWdef, gm_frm, hgd, i0, i1, i2, i3])
      refine ⟨⟨ofInSU hSU, mem_Gam_of fun v hv ↦ ldp_quo_out (hD0 g) hM (hDM g) (hdet g)
        ((hu g).out (hw g) hv) fun i j ↦ ?_⟩, ldp_of_dvd hM (hDM g) ?_⟩
      · exact hf _ _ (fun v hv ↦ (hu c).out (hw c) hv i j) (fun v hv ↦ (hu g).out (hw g) hv i j)
          (congrFun e2 (i, j)) v hv
      · exact ldp_quo_in (hD0 g) ((hu c).inn (hw c)) ((hu g).inn (hw g))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ c ∈ T, LDp (-k) (mat c) := by
    choose k hk using fun c : Z.Gloc Z.p ↦ exists_ldp (mat c)
    exact ⟨T.sup k, fun c hc ↦ (hk c).mono (neg_le_neg (Int.ofNat_le.2 (le_sup hc)))⟩
  refine ⟨k + M.factorization Z.p.prime, fun g ↦ ?_⟩
  obtain ⟨c, hc, γ, hγ⟩ := hT g trivial
  refine ⟨γ, ?_⟩
  have := (hk c hc).mul hγ
  rw [← mat_mul, mul_inv_cancel_left] at this
  exact this.mono (by push_cast; omega)

/-! ### Discreteness -/

/-- Vectors of length at most `C`, integral outside `p` and in `p^{-k} O³` at `p`. -/
def Near (k C : ℕ) : Set (Vec Z) := {u | Out u ∧ VD (-k) (mv (Z.loc Z.p) u) ∧ nr u ≤ C}

/-- Finitely many vectors of bounded length with bounded denominator. -/
theorem finite_vec (k C : ℕ) : (Near (Z := Z) k C).Finite := by
  set n := Z.p.prime ^ k
  have hn : n ≠ 0 := pow_ne_zero _ (prime_prime _).ne_zero
  have hfin : {u : Vec Z | ∀ i, u i ∈ zbox Z.δ (n * n * C + 1)}.Finite :=
    Set.Finite.pi' fun _ ↦ (zbox Z.δ (n * n * C + 1)).finite_toSet
  refine Set.Finite.of_finite_image (f := fun u ↦ (n : Z.K) • u) (hfin.subset ?_)
    fun a _ b _ e ↦ funext fun i ↦ nat_cancel hn (congrFun e i)
  rintro _ ⟨u, ⟨ho, hi, hC⟩, rfl⟩ i
  refine mem_zbox' (isZ_of fun v ↦ ?_) ((norm_le_nr _ i).trans ?_)
  · change QDp 0 (Z.loc v ((n : Z.K) * u i))
    rw [map_mul, map_natCast]
    by_cases hv : v = Z.p
    · subst hv; exact ((qdp_pow_mul (k := k)).2 (hi i)).mono (by omega)
    · exact qdp_nat_smul n (ho v hv i)
  · rw [nr_nat_smul]; push_cast; gcongr

theorem nr_col_le (g : Z.G) (j : Fin 3) : nr (Z := Z) (fun i ↦ mat g i j) ≤ (1 + Z.b₁ + Z.b₂ : ℕ) := by
  have e : sc (nr (Z := Z) fun i ↦ mat g i j) = (gram Z.b₁ Z.b₂ : M3 Z.K) j j := by
    rw [← h_self_eq, ← form_J]; exact (inSU_mat g).2.entry j j
  have e' := congrArg QuadraticAlgebra.re e
  rw [sc_re, gram_apply', if_pos rfl] at e'
  rw [e']
  push_cast
  fin_cases j <;> simp [QuadraticAlgebra.re_one] <;> linarith [(Nat.cast_nonneg Z.b₁ : (0:ℚ) ≤ Z.b₁), (Nat.cast_nonneg Z.b₂ : (0:ℚ) ≤ Z.b₂)]

theorem col_mem (g : Z.Gamma) {k : ℕ} (j : Fin 3)
    (h : VD (-k) (mv (Z.loc Z.p) fun i ↦ Z.elt g i j)) :
    (fun i ↦ Z.elt g i j) ∈ Near (Z := Z) k (1 + Z.b₁ + Z.b₂) :=
  ⟨fun _ hw i ↦ ldp_elt g hw i j, h, nr_col_le (g : Z.G) j⟩

/-- **Discreteness** of `Γ` in `G(ℚ_p)`. -/
theorem finite_gam (k : ℕ) : {γ : Z.Gamma | LDp (-k) (mat (toP Z γ))}.Finite :=
  Set.Finite.of_finite_image (f := fun γ : Z.Gamma ↦ fun j i ↦ Z.elt γ i j)
    ((Set.Finite.pi' fun _ ↦ finite_vec (Z := Z) k (1 + Z.b₁ + Z.b₂)).subset (by
      rintro _ ⟨γ, hγ, rfl⟩ j; exact col_mem γ j fun i ↦ hγ i j))
    fun a _ b _ e ↦ elt_inj (Matrix.ext fun i j ↦ congrFun (congrFun e j) i)

variable (Z) in
/-- **Cocompactness** of `Γ_H` in `H(ℚ_p)`. -/
theorem exists_cocompactH : ∃ k : ℕ, ∀ g : Z.Gloc Z.p, InH (mat g) → ∃ γ : Z.Gamma,
    InH (Z.elt γ) ∧ LDp (-k) (mat (toP Z γ * g)) := by
  classical
  obtain ⟨k, hk⟩ := exists_cocompact Z
  choose γ hγ using hk
  set F := (finite_vec (Z := Z) k (1 + Z.b₁ + Z.b₂)).toFinset
  have hc : ∀ g : Z.Gloc Z.p, InH (mat g) → col (Z.elt (γ g)) ∈ F := fun g hg ↦ by
    rw [Set.Finite.mem_toFinset]
    refine col_mem _ 0 fun i ↦ ?_
    have : QDp _ (col (mat (toP Z (γ g)) * mat g) i) := hγ g i 0
    rwa [col_mul_of_inH _ hg] at this
  obtain ⟨T, hT⟩ := exists_finset_of_label (G := Z.Gloc Z.p) (fun g ↦ InH (mat g))
    (fun g₀ g ↦ col (Z.elt (γ g₀)) = col (Z.elt (γ g))) (fun g ↦ lab F (col (Z.elt (γ g))))
    fun g₀ g h0 _ e ↦ eq_of_lab (hc g₀ h0) e
  choose l hl using fun g₀ : Z.Gloc Z.p ↦ exists_ldp (mat (toP Z (γ g₀))⁻¹)
  refine ⟨T.sup l + k, fun g hg ↦ ?_⟩
  obtain ⟨g₀, h0, e⟩ := hT g hg
  refine ⟨(γ g₀)⁻¹ * γ g, ?_, ?_⟩
  · rw [inH_iff_col, elt_mul, col_mul, ← e, ← col_mul, elt_inv_mul, col_one]
  · have := ((hl g₀).mono (neg_le_neg (Int.ofNat_le.2 (le_sup (f := l) h0)))).mul (hγ g)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_assoc, mat_mul]
    exact this.mono (by push_cast; omega)

end

end ShellLib
