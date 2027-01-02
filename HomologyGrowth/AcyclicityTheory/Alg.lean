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

public import HomologyGrowth.AcyclicityTheory.Flag
public import HomologyGrowth.Shared.IDat

@[expose] public section

/-!
# The algebra of operators and compatible forms
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AcyclicityTheory.Iso

open Matrix ReductionTheory Shared

noncomputable section

variable {n a : ℕ}

/-! ### Generic adjoints -/

/-- The adjoint of `x` for the form `G` with inverse `Gi`. -/
def ad (G Gi x : MR n) : MR n := Gi * xᵀ * G

theorem comm_inv {G Gi x : MR n} (h : G * Gi = 1) (c : Commute G x) : Commute Gi x :=
  Commute.units_inv_left (u := ⟨G, Gi, h, mul_eq_one_comm.1 h⟩) c

theorem adj_ad {G Gi : MR n} (h : G * Gi = 1) (x : MR n) : Adj G x (ad G Gi x) := by
  rw [Adj, ad, ← mul_assoc, ← mul_assoc, h, one_mul]

theorem ad_ad {G Gi : MR n} (hG : Gᵀ = G) (h : G * Gi = 1) (x : MR n) :
    ad G Gi (ad G Gi x) = x := by
  have : Giᵀ = Gi := by
    have e : G * Giᵀ = 1 := by rw [← hG, ← transpose_mul, mul_eq_one_comm.1 h, transpose_one]
    rw [← mul_one Giᵀ, ← h, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  rw [ad, ad, transpose_mul, transpose_mul, transpose_transpose, hG, this]
  simp only [← mul_assoc, mul_eq_one_comm.1 h, one_mul]
  rw [mul_assoc, mul_eq_one_comm.1 h, mul_one]

/-- Adjoints pass from `G` to `H` when `Gi H` commutes with the adjoint. -/
theorem adj_pass {G Gi H x y : MR n} (h : G * Gi = 1) (e : Adj G x y)
    (c : Commute (Gi * H) y) : Adj H x y := by
  have eH : H = G * (Gi * H) := by rw [← mul_assoc, h, one_mul]
  rw [Adj, eH, ← mul_assoc, e, mul_assoc, ← c.eq, ← mul_assoc]

theorem ad_conj {G Gi J Ji : MR n} (hJ : Jᵀ = J) (hJi : J * Ji = 1) (x : MR n) :
    ad G Gi (ad J Ji x) = Gi * J * x * (Ji * G) := by
  have : Jiᵀ = Ji := by
    have e : J * Jiᵀ = 1 := by rw [← hJ, ← transpose_mul, mul_eq_one_comm.1 hJi, transpose_one]
    rw [← mul_one Jiᵀ, ← hJi, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  simp only [ad, transpose_mul, transpose_transpose, hJ, this, mul_assoc]

/-! ### The data -/

theorem mr_mul_inv (g : GQ n) : mr (gm g) * mr (gi g) = 1 := (fr g).AB

theorem mr_add (A B : MQ n) : mr (A + B) = mr A + mr B := map_add _ _ _
theorem mr_zero : mr (0 : MQ n) = 0 := map_zero _
theorem mr_smul (c : ℚ) (A : MQ n) : mr (c • A) = (c : ℝ) • mr A := by ext i j; simp

variable (D : IDat n a)

/-- The real form. -/
abbrev JR : MR n := mr (gm D.J)
abbrev JRi : MR n := mr (gi D.J)
/-- The real operators. -/
abbrev cR (j : Fin a) : MR n := mr (D.c j)

theorem JR_t : (JR D)ᵀ = JR D := by rw [JR, ← mr_t, D.symm]

theorem c_mem (j : Fin a) : D.c j ∈ D.alg := Submodule.subset_span ⟨j, rfl⟩
theorem cR_mem (j : Fin a) : cR D j ∈ D.algR := Submodule.subset_span ⟨j, rfl⟩

theorem mr_mem {x : MQ n} (hx : x ∈ D.alg) : mr x ∈ D.algR := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact cR_mem D j
  | zero => rw [mr_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [mr_add]; exact add_mem h1 h2
  | smul c x _ h => rw [mr_smul]; exact Submodule.smul_mem _ _ h

theorem one_memR : (1 : MR n) ∈ D.algR := mr_one (n := n) ▸ mr_mem D D.one_mem

theorem mul_memR {x y : MR n} (hx : x ∈ D.algR) (hy : y ∈ D.algR) : x * y ∈ D.algR := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
    rw [← mr_mul]; exact mr_mem D (D.mul_mem i j)
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul_left r x y _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h
  | smul_right r x y _ _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h

/-- `X` commutes with the algebra. -/
def Cen (X : MR n) : Prop := ∀ x ∈ D.algR, Commute X x

variable {D}

theorem cen_of {X : MR n} (h : ∀ j, Commute X (cR D j)) : Cen D X := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => exact Commute.zero_right X
  | add x y _ _ h1 h2 => exact h1.add_right h2
  | smul c x _ h => exact h.smul_right c

theorem cen_of_mem {x : MR n} (hx : x ∈ D.algR) : Cen D x := cen_of fun j => by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    change mr _ * mr _ = mr _ * mr _
    rw [← mr_mul, ← mr_mul, D.comm]
  | zero => exact Commute.zero_left _
  | add x y _ _ h1 h2 => exact h1.add_left h2
  | smul c x _ h => exact h.smul_left c

theorem ad_mem {G Gi : MR n} (h : ∀ j, ad G Gi (cR D j) ∈ D.algR) {x : MR n}
    (hx : x ∈ D.algR) : ad G Gi x ∈ D.algR := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => simp [ad]
  | add x y _ _ h1 h2 =>
    rw [ad, transpose_add, mul_add, add_mul]; exact add_mem h1 h2
  | smul c x _ h =>
    rw [ad, transpose_smul, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ h

theorem ad0_mem {x : MR n} (hx : x ∈ D.algR) : ad D.G0 D.G0i x ∈ D.algR := ad_mem D.G0_adj hx

theorem adJ_mem {x : MR n} (hx : x ∈ D.algR) : ad (JR D) (JRi D) x ∈ D.algR :=
  ad_mem (fun j => by have := mr_mem D (D.adj_mem j); rwa [mr_mul, mr_mul] at this) hx

variable (D) in
/-- Conjugation by the Cartan involution of the base form. -/
def kap (x : MR n) : MR n := D.G0i * JR D * x * (JRi D * D.G0)

theorem kap_mem {x : MR n} (hx : x ∈ D.algR) : kap D x ∈ D.algR := by
  rw [kap, ← ad_conj (JR_t D) (mr_mul_inv D.J)]; exact ad0_mem (adJ_mem hx)

theorem sig_tau {G Gi : MR n} (h : G * Gi = 1) : Gi * JR D * (JRi D * G) = 1 := by
  rw [mul_assoc, ← mul_assoc (JR D), mr_mul_inv, one_mul, mul_eq_one_comm.1 h]

theorem kap_kap {x : MR n} (hx : x ∈ D.algR) : kap D (kap D x) = x := by
  have c : Cen D (D.G0i * JR D * (D.G0i * JR D)) := cen_of fun j => by
    simpa only [mul_assoc] using (show Commute _ _ from D.G0_dual j)
  have e := sig_tau (D := D) D.G0_mul
  calc kap D (kap D x) = D.G0i * JR D * (D.G0i * JR D) * x * (JRi D * D.G0) *
        (JRi D * D.G0) := by simp only [kap, mul_assoc]
    _ = x * (D.G0i * JR D * (D.G0i * JR D * (JRi D * D.G0)) * (JRi D * D.G0)) := by
        rw [(c x hx).eq]; simp only [mul_assoc]
    _ = x := by rw [e, mul_one, e, mul_one]

/-! ### Compatible forms -/

variable (D) in
/-- Compatibility of a form with the algebra. -/
def Cpt (G : MR n) : Prop := Cen D (D.G0i * G)

theorem cpt_G0 : Cpt D D.G0 := fun x _ => by
  rw [mul_eq_one_comm.1 D.G0_mul]; exact Commute.one_left x

theorem Cpt.adj {G x : MR n} (h : Cpt D G) (hx : x ∈ D.algR) :
    Adj G x (ad D.G0 D.G0i x) := adj_pass D.G0_mul (adj_ad D.G0_mul x) (h _ (ad0_mem hx))

theorem Cpt.adj' {G x : MR n} (h : Cpt D G) (hx : x ∈ D.algR) :
    Adj G (ad D.G0 D.G0i x) x := by
  have := h.adj (ad0_mem hx); rwa [ad_ad D.G0_symm D.G0_mul] at this

theorem Cpt.inv {F : Fr n} (h : Cpt D (gr F)) : Cen D (gri F * D.G0) := fun x hx =>
  comm_inv (G := D.G0i * gr F) (by
    rw [mul_assoc, ← mul_assoc (gr F), gr_gri, one_mul, mul_eq_one_comm.1 D.G0_mul]) (h x hx)

theorem Cpt.sig {F : Fr n} (h : Cpt D (gr F)) {x : MR n} (hx : x ∈ D.algR) :
    sw (JR D) F * x = kap D x * sw (JR D) F := by
  have e : sw (JR D) F = gri F * D.G0 * (D.G0i * JR D) := by
    rw [sw, mul_assoc, ← mul_assoc D.G0, D.G0_mul, one_mul]
  have e2 : D.G0i * JR D * x = kap D x * (D.G0i * JR D) := by
    rw [kap, mul_assoc _ _ (D.G0i * JR D), mul_eq_one_comm.1 (sig_tau (D := D) D.G0_mul),
      mul_one]
  rw [e, mul_assoc, e2, ← mul_assoc, (h.inv _ (kap_mem hx)).eq, mul_assoc]

theorem Cpt.sig2 {F : Fr n} (h : Cpt D (gr F)) : Cen D (sw (JR D) F * sw (JR D) F) :=
  fun x hx => by
    change _ * x = x * _
    rw [mul_assoc, h.sig hx, ← mul_assoc, h.sig (kap_mem hx), kap_kap hx, mul_assoc]

theorem Cpt.trans {F G : Fr n} (h : Cpt D (gr F)) (c : Cen D (gri F * gr G)) : Cpt D (gr G) :=
  fun x hx => by
    have := (h x hx).mul_left (c x hx)
    rwa [mul_assoc, ← mul_assoc (gr F), gr_gri, one_mul] at this

theorem Cpt.sw_conj {M : Fr n} (h : Cpt D (gr M)) (hM : SD (JR D) M) {x : MR n}
    (hx : x ∈ D.algR) : sw (JR D) M * x * sw (JR D) M = kap D x := by
  rw [h.sig hx, mul_assoc, show sw (JR D) M * sw (JR D) M = 1 by
    rw [sw, mul_assoc, ← mul_assoc (JR D), (sd_iff _ _).1 hM, gri_gr], mul_one]

/-- The base frame. -/
theorem exists_F0 : ∃ F : Fr n, gr F = D.G0 := PD.exists_fr ⟨D.G0_symm, D.G0_pos⟩

/-- Compatible self-dual means. -/
theorem exists_cmean {F : Fr n} (h : Cpt D (gr F)) :
    ∃ M : Fr n, IsMean (JR D) F M ∧ SD (JR D) M ∧ Cpt D (gr M) := by
  obtain ⟨M, h1, h2, h3⟩ := exists_mean (JR_t D) (mr_mul_inv D.J) F
  refine ⟨M, h1, h2, h.trans fun x hx => h3 x ?_⟩
  have := (h.sig2 x hx).eq
  simpa only [sw, mul_assoc] using this

/-- A uniform bound for the operators in all compatible frames. -/
theorem exists_opb : ∃ C : ℝ, 1 ≤ C ∧ ∀ F : Fr n, Cpt D (gr F) →
    ∀ j v, F.q (cR D j *ᵥ v) ≤ C * F.q v := by
  obtain ⟨F0, hF0⟩ := exists_F0 (D := D)
  obtain ⟨C, hC, H⟩ := exists_common (Set.finite_univ (α := Fin a))
    (fun j c => ∀ v, F0.q (cR D j *ᵥ v) ≤ c * F0.q v)
    (fun _ _ _ hle h v => (h v).trans (mul_le_mul_of_nonneg_right hle (F0.q_nonneg v)))
    fun j _ => by
      obtain ⟨c, -, hc⟩ := Fr.exists_le (cj F0 (cR D j))
      exact ⟨c, fun v => by have := hc (F0.A *ᵥ v); rwa [cj_mv] at this⟩
  refine ⟨C, hC, fun F hF j v => bound_transfer (H j trivial) ?_ v⟩
  rw [show gri F0 = D.G0i by
    rw [← mul_one (gri F0), ← D.G0_mul, ← mul_assoc, ← hF0, gri_gr, one_mul]]
  exact hF _ (cR_mem D j)

/-! ### Action of the group -/

theorem cen_U {g : GQ n} (hg : g ∈ D.U) : Cen D (mr (gm g)) := cen_of fun j => by
  change mr _ * mr _ = mr _ * mr _
  rw [← mr_mul, ← mr_mul, hg.1.2 j]

theorem iso_U {g : GQ n} (hg : g ∈ D.U) : (mr (gm g))ᵀ * JR D * mr (gm g) = JR D := by
  rw [← mr_t, JR, ← mr_mul, ← mr_mul, hg.1.1]

theorem cen_ad0 {X : MR n} (h : Cen D X) : Cen D (ad D.G0 D.G0i X) := fun x hx => by
  have e := congrArg (ad D.G0 D.G0i) (h _ (ad0_mem hx)).eq
  have m : ∀ y z, ad D.G0 D.G0i (y * z) = ad D.G0 D.G0i z * ad D.G0 D.G0i y := fun y z => by
    simp only [ad, transpose_mul, mul_assoc]
    rw [← mul_assoc D.G0, D.G0_mul, one_mul]
  rw [m, m, ad_ad D.G0_symm D.G0_mul] at e
  exact e.symm

theorem Cpt.congr {G X : MR n} (h : Cpt D G) (hX : Cen D X) : Cpt D (Xᵀ * G * X) :=
  fun x hx => by
    have : D.G0i * (Xᵀ * G * X) = ad D.G0 D.G0i X * (D.G0i * G) * X := by
      simp only [ad, mul_assoc]; rw [← mul_assoc D.G0, D.G0_mul, one_mul]
    rw [this]
    exact ((cen_ad0 hX x hx).mul_left (h x hx)).mul_left (hX x hx)

end

end AcyclicityTheory.Iso
