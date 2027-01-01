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
public import CubicKernel.Algebra.Ram

@[expose] public section

/-! # Matrix models at split places; the facts `OrderApi` -/

open TensorProduct CubicKernel.Defs Module WithZero

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace CubicKernel.Arith

open CubicKernel.Core

noncomputable section

variable {Z : Setup} {v : Place}

/-! ## Matrices with deep entries -/

/-- Every entry of `A` lies in `p^n ℤ_v`. -/
def MDp (v : Place) (n : ℤ) (A : M3 (Kv v)) : Prop := ∀ i j, VDeep v n (A i j)

theorem mdp_zero (n : ℤ) : MDp v n 0 := fun _ _ ↦ vdeep_zero n

theorem MDp.add {n : ℤ} {A B : M3 (Kv v)} (hA : MDp v n A) (hB : MDp v n B) : MDp v n (A + B) :=
  fun i j ↦ VDeep.add (hA i j) (hB i j)

theorem MDp.neg {n : ℤ} {A : M3 (Kv v)} (hA : MDp v n A) : MDp v n (-A) :=
  fun i j ↦ VDeep.neg (hA i j)

theorem MDp.sub {n : ℤ} {A B : M3 (Kv v)} (hA : MDp v n A) (hB : MDp v n B) : MDp v n (A - B) :=
  fun i j ↦ VDeep.sub (hA i j) (hB i j)

theorem MDp.mono {m n : ℤ} {A : M3 (Kv v)} (hA : MDp v n A) (h : m ≤ n) : MDp v m A :=
  fun i j ↦ VDeep.mono (hA i j) h

theorem MDp.smul {m n : ℤ} {r : Kv v} {A : M3 (Kv v)} (hr : VDeep v m r) (hA : MDp v n A) :
    MDp v (m + n) (r • A) := fun i j ↦ VDeep.mul hr (hA i j)

theorem MDp.smul' {r : Kv v} {A : M3 (Kv v)} (hr : VDeep v 0 r) (hA : MDp v 0 A) :
    MDp v 0 (r • A) := fun i j ↦ VDeep.mul' hr (hA i j)

theorem MDp.mul {m n : ℤ} {A B : M3 (Kv v)} (hA : MDp v m A) (hB : MDp v n B) :
    MDp v (m + n) (A * B) := fun i j ↦ by
  rw [Matrix.mul_apply]; exact vdeep_sum _ fun k _ ↦ VDeep.mul (hA i k) (hB k j)

theorem MDp.mul' {A B : M3 (Kv v)} (hA : MDp v 0 A) (hB : MDp v 0 B) : MDp v 0 (A * B) := by
  simpa using hA.mul hB

theorem mdp_one : MDp v 0 1 := fun i j ↦ by
  rw [Matrix.one_apply]; split_ifs
  exacts [vdeep_one, vdeep_zero _]

theorem mdp_sum {ι : Type} (s : Finset ι) {n : ℤ} {f : ι → M3 (Kv v)}
    (h : ∀ i ∈ s, MDp v n (f i)) : MDp v n (∑ i ∈ s, f i) := fun a b ↦ by
  rw [Matrix.sum_apply]; exact vdeep_sum s fun i hi ↦ h i hi a b

theorem exists_mdp (A : M3 (Kv v)) : ∃ k : ℕ, MDp v (-k) A :=
  let ⟨k, hk⟩ := exists_vdeep_all fun p : Fin 3 × Fin 3 ↦ A p.1 p.2
  ⟨k, fun i j ↦ hk (i, j)⟩

theorem mdp_zpow_smul {m n : ℤ} {A : M3 (Kv v)} :
    MDp v (m + n) ((v.prime : Kv v) ^ m • A) ↔ MDp v n A :=
  forall_congr' fun i ↦ forall_congr' fun j ↦ vdeep_zpow_mul

theorem sum_single {K : Type} [CommRing K] (A : M3 K) :
    ∑ p : Fin 3 × Fin 3, A p.1 p.2 • Matrix.single p.1 p.2 (1 : K) = A := by
  ext i j
  simp [Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and]

theorem exists_mdp_of_dp (f : Z.Dv v →ₗ[Kv v] M3 (Kv v)) :
    ∃ k : ℕ, ∀ n x, Dp v n x → MDp v (n - k) (f x) := by
  choose m hm using fun i ↦ exists_mdp (f (Z.loc v (ob Z i)))
  refine ⟨Finset.univ.sup m, fun n x hx ↦ ?_⟩
  rw [← sum_co x, map_sum]
  refine mdp_sum _ fun i _ ↦ ?_
  rw [map_smul, sub_eq_add_neg]
  exact MDp.smul (hx i) ((hm i).mono (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ i)))))

theorem exists_dp_of_mdp (f : M3 (Kv v) →ₗ[Kv v] Z.Dv v) :
    ∃ k : ℕ, ∀ n A, MDp v n A → Dp v (n - k) (f A) := by
  choose m hm using fun p : Fin 3 × Fin 3 ↦ exists_dp (f (Matrix.single p.1 p.2 1))
  refine ⟨Finset.univ.sup m, fun n A hA ↦ ?_⟩
  rw [← sum_single A, map_sum]
  refine dp_sum _ fun p _ ↦ ?_
  rw [map_smul, sub_eq_add_neg]
  exact Dp.smul (hA p.1 p.2) ((hm p).mono (neg_le_neg (Int.ofNat_le.2 (Finset.le_sup (Finset.mem_univ p)))))

/-! ## A triangular basis of the lattice of first columns -/

/-- A bounded set of values containing a nonzero one has a value of least depth. -/
theorem exists_max_valued {α : Type} (P : α → Prop) (f : α → Kv v) {k : ℤ}
    (hk : ∀ x, P x → VDeep v k (f x)) {x₀ : α} (hx₀ : P x₀) (h0 : f x₀ ≠ 0) :
    ∃ x, P x ∧ f x ≠ 0 ∧ ∀ y, P y → Valued.v (f y) ≤ Valued.v (f x) := by
  obtain ⟨n₀, hn₀⟩ := exists_valued_eq h0
  obtain ⟨n, ⟨x, hx, hx0, hn⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun n => ∃ x, P x ∧ f x ≠ 0 ∧ Valued.v (f x) = exp (-n))
    ⟨k, fun n ⟨x, hx, _, hn⟩ => by
      have := hk x hx; rwa [VDeep, hn, exp_le_exp, neg_le_neg_iff] at this⟩ ⟨n₀, x₀, hx₀, h0, hn₀⟩
  refine ⟨x, hx, hx0, fun y hy ↦ ?_⟩
  by_cases hy0 : f y = 0
  · rw [hy0, map_zero]; exact zero_le
  obtain ⟨m, hm⟩ := exists_valued_eq hy0
  rw [hn, hm, exp_le_exp, neg_le_neg_iff]; exact hmin m ⟨y, hy, hy0, hm⟩

/-- Conjugation by an invertible matrix. -/
def conjM {F : Type} [Field F] (g h : M3 F) (hgh : g * h = 1) (hhg : h * g = 1) :
    M3 F ≃ₐ[F] M3 F where
  toFun m := h * m * g
  invFun m := g * m * h
  left_inv m := by
    change g * (h * m * g) * h = m
    rw [mul_assoc g, mul_assoc, hgh, mul_one, ← mul_assoc, hgh, one_mul]
  right_inv m := by
    change h * (g * m * h) * g = m
    rw [mul_assoc h, mul_assoc, hhg, mul_one, ← mul_assoc, hhg, one_mul]
  map_mul' m n := by
    rw [show h * m * g * (h * n * g) = h * m * (g * h) * n * g by simp only [mul_assoc], hgh,
      mul_one]; simp only [mul_assoc]
  map_add' m n := by rw [mul_add, add_mul]
  commutes' r := by
    rw [← _root_.Algebra.commutes, mul_assoc, hhg, mul_one]

theorem mul_col {F : Type} [CommRing F] (A B : M3 F) (j : Fin 3) :
    (fun i ↦ (A * B) i j) = A.mulVec fun i ↦ B i j := rfl

/-- A triangular change of basis and its coordinates. -/
theorem exists_tri_change {F : Type} [Field F] (a b c d e f : F) (ha : a ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) : ∃ g g' : M3 F, g * g' = 1 ∧ g' * g = 1 ∧
      g = !![a, 0, 0; b, d, 0; c, e, f] ∧ ∀ w : Fin 3 → F, g'.mulVec w =
        ![w 0 / a, (w 1 - w 0 / a * b) / d,
          (w 2 - w 0 / a * c - (w 1 - w 0 / a * b) / d * e) / f] := by
  refine ⟨!![a, 0, 0; b, d, 0; c, e, f],
    !![a⁻¹, 0, 0; -(b / (a * d)), d⁻¹, 0; (b * e - c * d) / (a * d * f), -(e / (d * f)), f⁻¹],
    ?_, ?_, rfl, fun w ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp <;> ring

/-- `O ⊗ ℤ_v` lies in the preimage of `M₃(ℤ_v)` under some isomorphism. -/
theorem exists_le_model (e : Z.Dv v ≃ₐ[Kv v] M3 (Kv v)) :
    ∃ e' : Z.Dv v ≃ₐ[Kv v] M3 (Kv v), ∀ x, Dp v 0 x → MDp v 0 (e' x) := by
  let col : Z.Dv v → Fin 3 → Kv v := fun x i ↦ e x i 0
  obtain ⟨C, h1⟩ := exists_mdp_of_dp e.toLinearMap
  obtain ⟨D, h2⟩ := exists_dp_of_mdp e.symm.toLinearMap
  set d : Kv v := (v.prime : Kv v) ^ (D : ℤ) with hdd
  have hd : d ≠ 0 := zpow_ne_zero _ prime_ne_zero'
  have hsing : ∀ i, Dp v 0 (e.symm (Matrix.single i 0 d)) := fun i ↦ by
    have := h2 D (Matrix.single i 0 d) fun k l ↦ by
      rw [Matrix.single_apply]; split_ifs
      exacts [vdeep_of_valued (valued_pow_prime _), vdeep_zero _]
    simpa using this
  have hbd : ∀ x, Dp v 0 x → ∀ i, VDeep v (-C) (col x i) := fun x hx i ↦ by
    simpa [col] using h1 _ x hx i 0
  have csub : ∀ (x y : Z.Dv v) (r : Kv v) i, col (x - r • y) i = col x i - r * col y i := by
    intro x y r i; simp [col]
  obtain ⟨u, hu, hu0, humax⟩ := exists_max_valued (Dp v 0) (fun x ↦ col x 0)
    (fun x hx ↦ hbd x hx 0) (hsing 0) (by simpa [col] using hd)
  obtain ⟨w, ⟨hw, hw0⟩, hw1, hwmax⟩ := exists_max_valued (fun x ↦ Dp v 0 x ∧ col x 0 = 0)
    (fun x ↦ col x 1) (fun x hx ↦ hbd x hx.1 1) (x₀ := e.symm (Matrix.single 1 0 d))
    ⟨hsing 1, by simp [col]⟩ (by simpa [col] using hd)
  obtain ⟨y, ⟨hy, hy0, hy1⟩, hy2, hymax⟩ := exists_max_valued
    (fun x ↦ Dp v 0 x ∧ col x 0 = 0 ∧ col x 1 = 0)
    (fun x ↦ col x 2) (fun x hx ↦ hbd x hx.1 2) (x₀ := e.symm (Matrix.single 2 0 d))
    ⟨hsing 2, by simp [col], by simp [col]⟩ (by simpa [col] using hd)
  obtain ⟨g, g', hgg, hgg', hg, hform⟩ := exists_tri_change (col u 0) (col u 1) (col u 2)
    (col w 1) (col w 2) (col y 2) hu0 hw1 hy2
  have hcoord : ∀ x, Dp v 0 x → ∀ i, VDeep v 0 (g'.mulVec (col x) i) := by
    intro x hx
    have s0 := vdeep_div hu0 (humax x hx)
    set s := col x 0 / col u 0 with hs
    have x1 : Dp v 0 (x - s • u) := hx.sub (hu.smul0 s0)
    have x10 : col (x - s • u) 0 = 0 := by rw [csub, hs, div_mul_cancel₀ _ hu0, sub_self]
    have t0 := vdeep_div hw1 (hwmax _ ⟨x1, x10⟩)
    rw [csub] at t0
    set t := (col x 1 - s * col u 1) / col w 1 with ht
    have r0 := vdeep_div hy2 (hymax _ ⟨x1.sub (hw.smul0 t0),
      by rw [csub, x10, hw0]; simp, by rw [csub, csub, ht, div_mul_cancel₀ _ hw1, sub_self]⟩)
    rw [csub, csub] at r0
    rw [hform]
    intro i; fin_cases i
    exacts [s0, t0, r0]
  refine ⟨e.trans (conjM g g' hgg hgg'), fun x hx i j ↦ ?_⟩
  change VDeep v 0 ((g' * e x * g) i j)
  have key : ∀ z, Dp v 0 z → (fun i ↦ g i j) = col z → VDeep v 0 ((g' * e x * g) i j) := by
    intro z hz hcz
    have := hcoord _ (hx.mul' hz) i
    have e1 : col (x * z) = (e x).mulVec (col z) := by simp only [col, map_mul]; rfl
    rw [e1, ← hcz, Matrix.mulVec_mulVec] at this
    exact this
  fin_cases j
  · exact key u hu (by ext i; fin_cases i <;> simp [hg])
  · exact key w hw (by ext i; fin_cases i <;> simp [hg, hw0])
  · exact key y hy (by ext i; fin_cases i <;> simp [hg, hy0, hy1])

theorem exists_model_equiv (e : Z.Dv v ≃ₐ[Kv v] M3 (Kv v)) :
    ∃ e' : Z.Dv v ≃ₐ[Kv v] M3 (Kv v), ∀ (n : ℕ) x, Dp v n x ↔ MDp v n (e' x) := by
  obtain ⟨e', he'⟩ := exists_le_model e
  obtain ⟨D, h2⟩ := exists_dp_of_mdp e'.symm.toLinearMap
  have h0 : ∀ x, Dp v 0 x ↔ MDp v 0 (e' x) := fun x ↦ ⟨he' x, fun hx ↦
    dp_of_overorder (fun x ↦ MDp v 0 (e' x)) D (fun _ _ a b ↦ by rw [map_add]; exact a.add b)
      (fun _ a ↦ by rw [map_neg]; exact a.neg) (fun _ _ a b ↦ by rw [map_mul]; exact a.mul' b)
      he' (fun y hy ↦ by simpa using h2 0 _ hy) hx⟩
  refine ⟨e', fun n x ↦ ?_⟩
  have a := dp_zpow_smul (m := -(n : ℤ)) (n := n) (x := x)
  have b := mdp_zpow_smul (m := -(n : ℤ)) (n := n) (A := e' x)
  rw [neg_add_cancel] at a b
  rw [← a, ← b, h0, map_smul]

/-! ## The model -/

/-- The induced isomorphism `G_v ≃ SL₃(ℚ_v)`. -/
def modelEquiv (ψ : Z.Dv v ≃ₐ[Kv v] M3 (Kv v)) : Z.Gv v ≃* SL3 (Kv v) where
  toFun g := ⟨ψ (Z.lval g), by rw [det_algEquiv, nrdB_lval]⟩
  invFun A := mkGv (ψ.symm A) (by rw [← det_algEquiv ψ, AlgEquiv.apply_symm_apply]; exact A.2)
  left_inv g := lval_inj (ψ.symm_apply_apply _)
  right_inv A := Subtype.ext (ψ.apply_symm_apply _)
  map_mul' g h := Subtype.ext (map_mul ψ _ _)

def mkModel (ψ : Z.Dv v ≃ₐ[Kv v] M3 (Kv v)) (h : ∀ (n : ℕ) x, Dp v n x ↔ MDp v n (ψ x)) :
    MatModel Z v where
  ψ := ψ
  charpoly x a b c hx := charpoly_of_hasChar (restrictHom ψ) hx
  mem n x := inOv_iff.trans (h n x)
  e := modelEquiv ψ
  e_eq _ := rfl
  mem_K n g := by
    rw [inK_iff, h, map_sub, map_one]; rfl

theorem nonempty_model (hv : ¬ Z.Ram v) : Nonempty (MatModel Z v) := by
  obtain ⟨e⟩ := not_isEmpty_iff.1 hv
  obtain ⟨ψ, h⟩ := exists_model_equiv e
  exact ⟨mkModel ψ h⟩

theorem orders : CubicKernel.Core.Contract.Orders := fun Z ↦
  { finite_ram := finite_ram'
    char := fun x ↦ ⟨_, _, _, hasChar x⟩
    char_int := fun x hx ↦ by
      obtain ⟨a, b, c, ha, hb, hc⟩ := coeffs_int hx
      exact ⟨-a, b, -c, hasChar_iff.2 (by simp [ha, hb, hc])⟩
    cayley := fun _ _ _ _ ↦ cayley'
    char_of_root := fun _ _ _ _ ↦ char_of_root'
    real := ⟨restrictHom (nonempty_real_split Z.rank).some, fun _ _ _ _ ↦ charpoly_of_hasChar _⟩
    model := fun _ ↦ nonempty_model
    ram_div := fun _ hv _ ↦ ram_div' hv
    ram_mem := fun _ hv _ hx ↦ inOv_iff.2 (dp_of_isIntegral hv hx)
    inNO_iff := fun _ hn x ↦ by simp only [inNO_iff' hn, inOv_iff]
    mem_gamma := fun g ↦ (mem_gamma' g).trans inNO_one.symm
    subgroup := fun v n ↦ ⟨Ksub Z v n, fun _ ↦ inK_iff.symm, fun _ _ hc hg ↦
      conj_mem_Ksub (inK_iff.1 hc) hg⟩
    anti := fun _ _ _ _ h hg ↦ inK_iff.2 (Ksub_anti h (inK_iff.1 hg))
    index := fun _ n ↦ by
      obtain ⟨T, hT⟩ := exists_index (Z := Z) n
      exact ⟨T, fun g hg ↦ by simpa only [inK_iff, ← mem_Ksub] using hT g (inK_iff.1 hg)⟩
    cong := fun _ hn ↦ ⟨congSub Z _, congSub_normal hn, congSub_finiteIndex hn,
      fun _ ↦ mem_congSub hn⟩ }

end

end CubicKernel.Arith
