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

public import SuperApproximation.Nori.Lift
public import SuperApproximation.Nori.Calc

/-!
# The characteristic zero core of Nori's theorem

`wv g = pr (g ^ N - 1)` is a conjugation equivariant polynomial map from automorphisms to the
Lie algebra, for a fixed exponent `N` given by Jordan's theorem. A set of automorphisms
passes the test on the factor `e` when no nonzero idempotent below `e` kills its image.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix
open Shared (QMat QVec LieModel killing)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)
open ProductTheory (MP ev gen cst linM ev_linM ev_gen ev_cst tan lie MGrp MDim MIrr sub_mcl)
open Aut (glue glue_l glue_r glue_mul glue_self ext_cut cut_congr)
open Idem (sp mem_sp')

noncomputable section

/-! ### The exponent -/

theorem exists_jN (D : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ (p : ℕ) [Fact p.Prime]
    (G : Type) [Group G] [Fintype G], p.Coprime (Fintype.card G) →
    ∀ (ρ : G →* Matrix (Fin D) (Fin D) (ZMod p)) (g h : G),
      ρ g ^ N * ρ h ^ N = ρ h ^ N * ρ g ^ N := jordan_mod D

/-- A fixed exponent for Jordan's theorem. -/
def jN (D : ℕ) : ℕ := (exists_jN D).choose

theorem jN_pos (D : ℕ) : 0 < jN D := (exists_jN D).choose_spec.1

theorem jN_spec {D p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]
    (hG : p.Coprime (Fintype.card G)) (ρ : G →* Matrix (Fin D) (Fin D) (ZMod p)) (g h : G) :
    ρ g ^ jN D * ρ h ^ jN D = ρ h ^ jN D * ρ g ^ jN D :=
  (exists_jN D).choose_spec.2 p G hG ρ g h

/-! ### Evaluation of polynomial matrices -/

section Ev
variable {D : ℕ} {K : Type} [Field K]

theorem ev_mul' (g : Mat D K) (M N : Mat D (MP (Fin D) K)) :
    (M * N).map (ev g) = M.map (ev g) * N.map (ev g) := Matrix.map_mul

theorem ev_pow' (g : Mat D K) (M : Mat D (MP (Fin D) K)) (n : ℕ) :
    (M ^ n).map (ev g) = M.map (ev g) ^ n := Matrix.map_pow _ _ _

theorem ev_sub' (g : Mat D K) (M N : Mat D (MP (Fin D) K)) :
    (M - N).map (ev g) = M.map (ev g) - N.map (ev g) := Matrix.map_sub _ (map_sub _) _ _

theorem ev_add' (g : Mat D K) (M N : Mat D (MP (Fin D) K)) :
    (M + N).map (ev g) = M.map (ev g) + N.map (ev g) := Matrix.map_add _ (map_add _) _ _

theorem dm_conj (g v a b : Mat D K) (M : Mat D (MP (Fin D) K)) :
    dm g v (cst a * M * cst b) = a * dm g v M * b := by
  simp [dm_mul, ev_mul']

theorem dm_mulL (g v a : Mat D K) (M : Mat D (MP (Fin D) K)) :
    dm g v (cst a * M) = a * dm g v M := by simp [dm_mul]

theorem dm_mulR (g v a : Mat D K) (M : Mat D (MP (Fin D) K)) :
    dm g v (M * cst a) = dm g v M * a := by simp [dm_mul]

theorem MGrp_pow {H : Set (Mat D K)} (hH : MGrp H) {a : Mat D K} (ha : a ∈ H) (n : ℕ) :
    a ^ n ∈ H := by
  induction n with
  | zero => exact hH.one
  | succ n ih => rw [pow_succ]; exact hH.mul _ ih _ ha

/-- A finite irreducible set is a point. -/
theorem eq_of_mirr_finite {S : Set (Mat D K)} (hS : MIrr S) (hf : S.Finite) {a b : Mat D K}
    (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  by_contra hne
  obtain ⟨i, j, hij⟩ : ∃ i j, a i j ≠ b i j := by
    by_contra h; push Not at h; exact hne (Matrix.ext h)
  have := Shared.Dim.Geo'.cut (MvPolynomial.X (i, j) - MvPolynomial.C (a i j)) hS
    (ProductTheory.mdim_one.2 hf) ⟨fl b, hb, by
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_ne_zero]; exact hij.symm⟩
  have h0 := Shared.Dim.Geo'.zero.1 this
  have : fl a ∈ (∅ : Set (Fin D × Fin D → K)) := h0 ▸ ⟨fun R hR => hR _ ha, by simp [fl]⟩
  exact this

end Ev

variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

/-! ### The test map -/

/-- The test vector of an automorphism. -/
def wv (g : Mat 𝔤.D K) : Vec 𝔤.D K := pr 𝔤 K (g ^ jN 𝔤.D - 1)

theorem wv_one : wv (𝔤 := 𝔤) (K := K) 1 = 0 := by simp [wv]

theorem wv_conj {g g' : Mat 𝔤.D K} (hg : IsHom g) (h1 : g * g' = 1) (h : Mat 𝔤.D K) :
    wv (g * h * g') = g *ᵥ wv h := by
  rw [wv, wv, conj_pow' h1, ← hg.pr_conj h1, mul_sub, sub_mul, mul_one, h1]

theorem wv_cut {f g : Mat 𝔤.D K} (hf : Idem f) : f *ᵥ wv g = pr 𝔤 K (f * g ^ jN 𝔤.D - f) := by
  rw [wv, ← pr_ZK_mul hf.mem, mul_sub, mul_one]

/-- No nonzero idempotent below `e` kills the test vectors of `H`. -/
def Crit (e : Mat 𝔤.D K) (H : Set (Mat 𝔤.D K)) : Prop :=
  ∀ f, Idem f → e * f = f → (∀ h ∈ H, f *ᵥ wv h = 0) → f = 0

theorem Crit.mono {e : Mat 𝔤.D K} {H H' : Set (Mat 𝔤.D K)} (h : Crit e H)
    (hH : ∀ g ∈ H, wv g ∈ Submodule.span K (wv '' H')) : Crit e H' := fun f hf hfe h0 =>
  h f hf hfe fun g hg =>
    (Submodule.span_le.2 (by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx) :
      _ ≤ LinearMap.ker f.mulVecLin) (hH g hg)

/-! ### Automorphisms of a factor -/

/-- The automorphisms supported on the factor `e`. -/
def AutE (e : Mat 𝔤.D K) : Set (Mat 𝔤.D K) := {g | Aut g ∧ (1 - e) * g = 1 - e}

theorem AutE.eq {e g : Mat 𝔤.D K} (he : Idem e) (hg : g ∈ AutE e) : glue e g 1 = g :=
  ext_cut (e := e) (glue_l he) ((glue_r he).trans ((mul_one _).trans hg.2.symm))

theorem cut_mem {e g : Mat 𝔤.D K} (he : Idem e) (hg : Aut g) : glue e g 1 ∈ AutE e :=
  ⟨hg.cut he, (glue_r he).trans (mul_one _)⟩

theorem cut_mul {e g h : Mat 𝔤.D K} (he : Idem e) (hg : Aut g) :
    glue e (g * h) 1 = glue e g 1 * glue e h 1 := by
  rw [glue_mul he hg.mem one_mem_EK, mul_one]

theorem cut_one (e : Mat 𝔤.D K) : glue e 1 1 = 1 := glue_self 1

theorem cut_pow {e g : Mat 𝔤.D K} (he : Idem e) (hg : Aut g) (n : ℕ) :
    glue e g 1 ^ n = glue e (g ^ n) 1 := by
  induction n with
  | zero => exact (cut_one e).symm
  | succ n ih => rw [pow_succ, pow_succ, ih, cut_mul he (hg.pow n)]

theorem wv_glue {e g : Mat 𝔤.D K} (he : Idem e) (hg : Aut g) :
    wv (glue e g 1) = e *ᵥ wv g := by
  rw [wv_cut he, wv, cut_pow he hg]
  congr 1
  refine ext_cut (e := e) ?_ ?_
  · rw [mul_sub, glue_l he, mul_one, mul_sub, ← mul_assoc, he.idem]
  · rw [mul_sub, glue_r he, sub_self, mul_sub, ← mul_assoc, he.compl_mul]; simp

theorem mgrp_autE {e : Mat 𝔤.D K} (he : Idem e) : MGrp (AutE e) where
  one := ⟨Aut.one, mul_one _⟩
  mul a ha b hb := ⟨ha.1.mul hb.1, by rw [← mul_assoc, ha.2, hb.2]⟩
  inv a ha := by
    obtain ⟨b, h1, h2, hb⟩ := ha.1.exists_inv
    refine ⟨b, ⟨hb, ?_⟩, h1⟩
    conv_lhs => rw [← ha.2]
    rw [mul_assoc, h1, mul_one]

theorem mgrp_cut {e : Mat 𝔤.D K} (he : Idem e) {H : Set (Mat 𝔤.D K)} (hH : MGrp H)
    (hA : ∀ g ∈ H, Aut g) : MGrp ((fun g => glue e g 1) '' H) where
  one := ⟨1, hH.one, cut_one e⟩
  mul := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨_, hH.mul a ha b hb, cut_mul he (hA a ha)⟩
  inv := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, h⟩ := hH.inv a ha
    exact ⟨_, ⟨b, hb, rfl⟩, by rw [← cut_mul he (hA a ha), h, cut_one]⟩

theorem AutE.wv_fix {e g : Mat 𝔤.D K} (he : Idem e) (hg : g ∈ AutE e) : e *ᵥ wv g = wv g := by
  conv_rhs => rw [← AutE.eq he hg]
  rw [wv_glue he hg.1]

theorem Nil.cut_eq {e : Mat 𝔤.D K} (he : Idem e) {x : Vec 𝔤.D K} (hx : Nil x) :
    E (e *ᵥ x) = glue e (E x) 1 := by
  refine ext_cut (e := e) ((hx.cut he).2.trans (glue_l he).symm) ?_
  have := (hx.cut he.compl).2
  have h0 : (1 - e) *ᵥ (e *ᵥ x) = 0 := by rw [mulVec_mulVec, he.compl_mul, zero_mulVec]
  rw [← (hx.cut he).1.cut he.compl |>.2, h0, E_zero, glue_r he]

theorem Nil.mem_autE {e : Mat 𝔤.D K} (he : Idem e) {x : Vec 𝔤.D K} (hx : Nil x)
    (h : e *ᵥ x = x) : E x ∈ AutE e := by
  have := hx.cut_eq he
  rw [h] at this
  rw [this]; exact cut_mem he hx.aut

theorem AutE.unip {e u : Mat 𝔤.D K} (he : Idem e) (hu : u ∈ AutE e)
    (hn : (u - 1) ^ 𝔤.D = 0) : Nil (Lg u) ∧ E (Lg u) = u ∧ e *ᵥ Lg u = Lg u := by
  obtain ⟨u', h1, -, -⟩ := hu.1.exists_inv
  obtain ⟨hx, hE⟩ := hu.1.unip h1 hn
  refine ⟨hx, hE, ?_⟩
  have := hx.cut_eq he
  rw [hE, AutE.eq he hu] at this
  rw [← (hx.cut he).1.lg, this]

/-! ### The inverse through the Killing form -/

theorem kill_symm (x y : Vec 𝔤.D K) :
    x ⬝ᵥ (rm K (killing 𝔤.ad) *ᵥ y) = y ⬝ᵥ (rm K (killing 𝔤.ad) *ᵥ x) := by
  rw [← ktr_ad, ← ktr_ad, ← trace_ad, ← trace_ad, trace_mul_comm]

theorem kill_T : (rm K (killing 𝔤.ad))ᵀ = rm K (killing 𝔤.ad) := by
  ext i j
  have := kill_symm (𝔤 := 𝔤) (K := K) (Pi.single j 1) (Pi.single i 1)
  simpa using this

theorem kill_inv_mul : rm K (killing 𝔤.ad)⁻¹ * rm K (killing 𝔤.ad) = 1 := by
  rw [← map_mul, nonsing_inv_mul _ kill_unit, map_one]

theorem kill_mul_inv : rm K (killing 𝔤.ad) * rm K (killing 𝔤.ad)⁻¹ = 1 :=
  mul_eq_one_comm.1 kill_inv_mul

variable (𝔤 K) in
/-- The inverse of an automorphism, as a linear function. -/
def kinv : Mat 𝔤.D K →ₗ[K] Mat 𝔤.D K :=
  LinearMap.mulRight K (rm K (killing 𝔤.ad)) ∘ₗ LinearMap.mulLeft K (rm K (killing 𝔤.ad)⁻¹) ∘ₗ
    (transposeLinearEquiv (Fin 𝔤.D) (Fin 𝔤.D) K K).toLinearMap

theorem kinv_apply (g : Mat 𝔤.D K) :
    kinv 𝔤 K g = rm K (killing 𝔤.ad)⁻¹ * gᵀ * rm K (killing 𝔤.ad) := rfl

theorem kill_pair (x y : Vec 𝔤.D K) :
    x ⬝ᵥ (rm K (killing 𝔤.ad) *ᵥ y) = (ad 𝔤 K x * ad 𝔤 K y).trace := by rw [trace_ad, ktr_ad]

theorem ext_pair {A B : Mat 𝔤.D K}
    (h : ∀ x y : Vec 𝔤.D K, x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y)) : A = B :=
  mat_ext fun y => funext fun i => by simpa using h (Pi.single i 1) y

theorem pair_T (A B : Mat 𝔤.D K) (x y : Vec 𝔤.D K) :
    x ⬝ᵥ ((Aᵀ * B) *ᵥ y) = (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec y Aᵀ B, mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec,
    dotProduct_comm]

theorem IsHom.kinv_mul {g g' : Mat 𝔤.D K} (hg : IsHom g) (h1 : g * g' = 1) :
    kinv 𝔤 K g * g = 1 := by
  have : gᵀ * rm K (killing 𝔤.ad) * g = rm K (killing 𝔤.ad) := ext_pair fun x y => by
    rw [← mulVec_mulVec, pair_T, kill_pair, kill_pair, ← hg.conj h1, ← hg.conj h1]
    have : g * ad 𝔤 K x * g' * (g * ad 𝔤 K y * g') = g * (ad 𝔤 K x * ad 𝔤 K y) * g' := by
      simp only [mul_assoc, ← mul_assoc g' g, mul_eq_one_comm.1 h1, one_mul]
    rw [this, trace_mul_cycle, mul_eq_one_comm.1 h1, one_mul]
  rw [kinv_apply, mul_assoc, mul_assoc, ← mul_assoc gᵀ, this, kill_inv_mul]

theorem IsHom.mul_kinv {g g' : Mat 𝔤.D K} (hg : IsHom g) (h1 : g * g' = 1) :
    g * kinv 𝔤 K g = 1 := mul_eq_one_comm.1 (hg.kinv_mul h1)

theorem IsHom.kinv_eq {g g' : Mat 𝔤.D K} (hg : IsHom g) (h1 : g * g' = 1) : kinv 𝔤 K g = g' :=
  ProductTheory.inv_unique (hg.mul_kinv h1) h1

theorem kinv_one : kinv 𝔤 K 1 = 1 := isHom_one.kinv_eq (mul_one 1)

theorem kinv_ad (x : Vec 𝔤.D K) : kinv 𝔤 K (ad 𝔤 K x) = -ad 𝔤 K x := by
  have : (ad 𝔤 K x)ᵀ * rm K (killing 𝔤.ad) = -(rm K (killing 𝔤.ad) * ad 𝔤 K x) :=
    ext_pair fun y z => by
      rw [neg_mulVec, dotProduct_neg, pair_T, ← mulVec_mulVec, kill_pair, kill_pair,
        jacobi, jacobi, mul_sub, sub_mul, trace_sub, trace_sub, mul_assoc,
        ← mul_assoc _ _ (ad 𝔤 K x), trace_mul_comm _ (ad 𝔤 K x), mul_assoc, neg_sub]
  rw [kinv_apply, mul_assoc, this, mul_neg, ← mul_assoc, kill_inv_mul, one_mul]

/-! ### The Lie algebra of a group of automorphisms -/

theorem lie_aut {S : Set (Mat 𝔤.D K)} (hS : ∀ g ∈ S, Aut g) {Y : Mat 𝔤.D K} (hY : Y ∈ lie S) :
    ad 𝔤 K (pr 𝔤 K Y) = Y := IsDer.eq fun x => by
  let L : Mat 𝔤.D K →ₗ[K] Mat 𝔤.D K := ad 𝔤 K ∘ₗ LinearMap.applyₗ x ∘ₗ mulVecBilin K K
  have := dm_eq hY (M := gen (Fin 𝔤.D) K * cst (ad 𝔤 K x)) (N := linM L * gen (Fin 𝔤.D) K)
    fun g hg => by
      rw [ev_mul', ev_mul', ev_gen, ev_cst, ev_linM]; exact (hS g hg).hom x
  have hL : ∀ g, L g = ad 𝔤 K (g *ᵥ x) := fun _ => rfl
  rw [dm_mulR, dm_mul, dm_gen, dm_linM, ev_gen, ev_linM, mul_one, hL, hL, one_mulVec] at this
  rw [eq_sub_iff_add_eq]; exact this.symm

theorem lie_autE {e : Mat 𝔤.D K} (he : Idem e) {S : Set (Mat 𝔤.D K)} (hS : S ⊆ AutE e)
    {Y : Mat 𝔤.D K} (hY : Y ∈ lie S) : ad 𝔤 K (pr 𝔤 K Y) = Y ∧ e *ᵥ pr 𝔤 K Y = pr 𝔤 K Y := by
  refine ⟨lie_aut (fun g hg => (hS hg).1) hY, ?_⟩
  have : (1 - e) * Y = 0 := ProductTheory.tan_lin' hY (LinearMap.mulLeft K (1 - e)) _ fun g hg => (hS hg).2
  rw [sub_mul, one_mul, sub_eq_zero] at this
  rw [← pr_ZK_mul he.mem, ← this]

/-- Upper bound for the dimension of a group of automorphisms of a factor. -/
theorem mdim_autE {e : Mat 𝔤.D K} (he : Idem e) {S : Set (Mat 𝔤.D K)} (hG : MGrp S)
    (hS : S ⊆ AutE e) : MDim S (Module.finrank K (sp e) + 1) := by
  refine ProductTheory.mdim_of_lie hG ?_
  let L : lie S →ₗ[K] sp e := LinearMap.codRestrict (sp e) (pr 𝔤 K ∘ₗ (lie S).subtype)
    fun Y => he.mem_sp.2 (lie_autE he hS Y.2).2
  refine LinearMap.finrank_le_finrank_of_injective (f := L) fun Y Z h => Subtype.ext ?_
  rw [← (lie_autE he hS Y.2).1, ← (lie_autE he hS Z.2).1]
  exact congrArg (fun w : sp e => ad 𝔤 K w) h

/-- If a linear function of the test vectors vanishes on `S`, it kills the Lie algebra. -/
theorem wv_lie {V : Type} [AddCommGroup V] [Module K V] {S : Set (Mat 𝔤.D K)}
    (L : Vec 𝔤.D K →ₗ[K] V) (h : ∀ g ∈ S, L (wv g) = 0) {Y : Mat 𝔤.D K} (hY : Y ∈ lie S) :
    L (pr 𝔤 K Y) = 0 := by
  have := lin_dm' hY ((gen (Fin 𝔤.D) K) ^ jN 𝔤.D) (L ∘ₗ pr 𝔤 K) ((L ∘ₗ pr 𝔤 K) 1) fun g hg => by
    rw [ev_pow', ev_gen, ← sub_eq_zero, ← map_sub]; exact h g hg
  rw [dm_pow _ (ev_gen 1), map_smul, smul_eq_zero, dm_gen] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 (jN_pos _).ne')

/-- If the commutators with `m` have vanishing test vectors, `m` fixes the Lie algebra. -/
theorem fix_of_comm {S : Set (Mat 𝔤.D K)} (hS : ∀ g ∈ S, Aut g) {m m' : Mat 𝔤.D K}
    (hm : Aut m) (h1 : m * m' = 1)
    (h : ∀ g ∈ S, ∀ g', g * g' = 1 → wv (m * g * m' * g') = 0) {x : Vec 𝔤.D K}
    (hx : ad 𝔤 K x ∈ lie S) : m *ᵥ x = x := by
  let C : Mat 𝔤.D (MP (Fin 𝔤.D) K) := cst m * gen (Fin 𝔤.D) K * cst m' * linM (kinv 𝔤 K)
  have hC : ∀ g, C.map (ev g) = m * g * m' * kinv 𝔤 K g := fun g => by
    simp only [C, ev_mul', ev_gen, ev_cst, ev_linM]
  have hC1 : C.map (ev 1) = 1 := by rw [hC, kinv_one, mul_one, mul_one, h1]
  have := lin_dm' hx (C ^ jN 𝔤.D) (pr 𝔤 K) (pr 𝔤 K 1) fun g hg => by
    obtain ⟨g', hg1, -, -⟩ := (hS g hg).exists_inv
    rw [ev_pow', hC, (hS g hg).kinv_eq hg1, ← sub_eq_zero, ← map_sub]; exact h g hg g' hg1
  rw [dm_pow _ hC1, map_smul, smul_eq_zero] at this
  have := this.resolve_left (Nat.cast_ne_zero.2 (jN_pos _).ne')
  simp only [C] at this
  rw [dm_mul, dm_conj, dm_gen, dm_linM, ev_linM, kinv_one, mul_one, ev_mul', ev_mul', ev_gen,
    ev_cst, ev_cst, mul_one, h1, one_mul, kinv_ad, hm.conj h1, ← sub_eq_add_neg, ← map_sub,
    pr_ad, sub_eq_zero] at this
  exact this

/-! ### Invariant subspaces -/

/-- `G` spans the adjoint operators on the factor `e`. -/
def Spans (e : Mat 𝔤.D K) (G : Set (Mat 𝔤.D K)) : Prop :=
  ∀ x, e * ad 𝔤 K x ∈ Submodule.span K ((e * ·) '' G)

theorem Spans.idem {e : Mat 𝔤.D K} (he : Idem e) {G : Set (Mat 𝔤.D K)} (hsp : Spans e G)
    {S : Set (Vec 𝔤.D K)} (hS : ∀ x ∈ S, e *ᵥ x = x) (hG : ∀ g ∈ G, ∀ x ∈ S, g *ᵥ x ∈ S) :
    ∃ f, Idem f ∧ e * f = f ∧ ∀ x, x ∈ Submodule.span K S ↔ f *ᵥ x = x := by
  have hle : ∀ x ∈ Submodule.span K S, e *ᵥ x = x := fun x hx =>
    he.mem_sp.1 ((Submodule.span_le.2 fun y hy => he.mem_sp.2 (hS y hy)) hx)
  have hst : ∀ g ∈ G, ∀ x ∈ Submodule.span K S, g *ᵥ x ∈ Submodule.span K S := fun g hg x hx =>
    (Submodule.span_le.2 fun y hy => Submodule.subset_span (hG g hg y hy) :
      _ ≤ (Submodule.span K S).comap g.mulVecLin) hx
  obtain ⟨f, hf, H⟩ := exists_idem (I := Submodule.span K S) fun z y hy => by
    have : (e * ad 𝔤 K z) *ᵥ y ∈ Submodule.span K S := by
      refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span K S).comap
        (LinearMap.applyₗ y ∘ₗ mulVecBilin K K)) (hsp z)
      rintro _ ⟨g, hg, rfl⟩
      change (e * g) *ᵥ y ∈ Submodule.span K S
      rw [← mulVec_mulVec, hle _ (hst g hg y hy)]; exact hst g hg y hy
    rwa [← mulVec_mulVec, ZK_mulVec_br he.mem, hle y hy] at this
  exact ⟨f, hf, hf.le_of_sp he fun x hx => he.mem_sp.2 (hle x ((H x).2 (hf.mem_sp.1 hx))), H⟩

theorem Idem.diff {e f : Mat 𝔤.D K} (he : Idem e) (hf : Idem f) : Idem (e * (1 - f)) :=
  he.mul hf.compl

/-- The core of Nori's theorem: an invariant set `S` spans the factor `e` when the test
passes and the `N`-th powers commute on every factor killing `S`. -/
theorem core {e : Mat 𝔤.D K} (he : Idem e) {G H : Set (Mat 𝔤.D K)} {S : Set (Vec 𝔤.D K)}
    (hsp : Spans e G) (hG : ∀ g ∈ G, Aut g) (hH : ∀ h ∈ H, Aut h)
    (hnorm : ∀ g ∈ G, ∀ g', g * g' = 1 → ∀ h ∈ H, g * h * g' ∈ H)
    (hS : ∀ x ∈ S, e *ᵥ x = x) (hSG : ∀ g ∈ G, ∀ x ∈ S, g *ᵥ x ∈ S)
    (hJ : ∀ f, Idem f → e * f = f → (∀ x ∈ S, f *ᵥ x = 0) → ∀ g ∈ H, ∀ h ∈ H,
      f * (g ^ jN 𝔤.D * h ^ jN 𝔤.D) = f * (h ^ jN 𝔤.D * g ^ jN 𝔤.D))
    (hC : Crit e H) (x : Vec 𝔤.D K) : e *ᵥ x ∈ Submodule.span K S := by
  obtain ⟨f, hf, hef, H0⟩ := hsp.idem he hS hSG
  set f' := e * (1 - f) with hf'
  have hf'i : Idem f' := he.diff hf
  have hef' : e * f' = f' := by rw [hf', ← mul_assoc, he.idem]
  have hkill : ∀ y ∈ S, f' *ᵥ y = 0 := fun y hy => by
    rw [← (H0 y).1 (Submodule.subset_span hy), mulVec_mulVec, hf', mul_assoc, hf.compl_mul]; simp
  have hJ' := hJ f' hf'i hef' hkill
  have hsum : f' = e - f := by rw [hf', mul_sub, mul_one, hef]
  clear_value f'
  obtain ⟨f₁, hf₁, hf₁f, H1⟩ := Spans.idem hf'i (G := G) (S := (fun h => f' *ᵥ wv h) '' H)
    (fun z => by
      have := Submodule.mem_map_of_mem (f := LinearMap.mulLeft K f') (hsp z)
      rw [Submodule.map_span, Set.image_image] at this
      simp only [LinearMap.mulLeft_apply, ← mul_assoc, comm_ZK hf'i.mem he.mem, hef'] at this
      exact this)
    (by rintro _ ⟨h, -, rfl⟩; exact hf'i.fix _)
    (by
      rintro g hg _ ⟨h, hh, rfl⟩
      obtain ⟨g', h1, -, -⟩ := (hG g hg).exists_inv
      exact ⟨_, hnorm g hg g' h1 h hh, by
        simp only [wv_conj (hG g hg).toIsHom h1, mulVec_mulVec, (hG g hg).comm hf'i.mem]⟩)
  have hfix : ∀ g ∈ H, f₁ * g ^ jN 𝔤.D = f₁ := fun g hg => mat_ext fun y => by
    rw [← comm_EK_ZK ((hH g hg).pow _).mem hf₁.mem, ← mulVec_mulVec]
    have : f₁ *ᵥ y ∈ LinearMap.eqLocus (g ^ jN 𝔤.D).mulVecLin LinearMap.id := by
      refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.eqLocus (g ^ jN 𝔤.D).mulVecLin
        LinearMap.id) ((H1 _).2 (hf₁.fix y))
      rintro _ ⟨h, hh, rfl⟩
      change g ^ jN 𝔤.D *ᵥ (f' *ᵥ wv h) = f' *ᵥ wv h
      have hp := (hH g hg).pow (jN 𝔤.D)
      obtain ⟨g', h1, h2, -⟩ := hp.exists_inv
      rw [wv_cut hf'i, ← hp.pr_conj h1]
      congr 1
      have hc : g ^ jN 𝔤.D * (f' * h ^ jN 𝔤.D - f') = (f' * h ^ jN 𝔤.D - f') * g ^ jN 𝔤.D := by
        rw [mul_sub, sub_mul, ← mul_assoc, hp.comm hf'i.mem, mul_assoc, hJ' g hg h hh, mul_assoc]
      rw [hc, mul_assoc, h1, mul_one]
    exact this
  have hz : f₁ = 0 := hC f₁ hf₁ (by rw [← hf₁f, ← mul_assoc, hef']) fun h hh => by
    rw [wv_cut hf₁, hfix h hh, sub_self, map_zero]
  have hz' : f' = 0 := hC f' hf'i hef' fun h hh => by
    have := (H1 (f' *ᵥ wv h)).1 (Submodule.subset_span ⟨h, hh, rfl⟩)
    rwa [hz, zero_mulVec, eq_comm] at this
  rw [hsum, sub_eq_zero] at hz'
  rw [H0, ← hz', he.fix]

/-- An irreducible group of automorphisms whose differences span passes the test. -/
theorem crit_of_irr {G : Set (Mat 𝔤.D K)} (hG : MGrp G) (hA : ∀ g ∈ G, Aut g) (hI : MIrr G)
    (hsp : ∀ x, ad 𝔤 K x ∈ Submodule.span K ((· - 1) '' G)) : Crit 1 G := by
  intro f hf _ h0
  by_contra hne
  let G' := (fun g => glue f g 1) '' G
  have hG' : MGrp G' := mgrp_cut hf hG hA
  have hsub : G' ⊆ AutE f := by rintro _ ⟨g, hg, rfl⟩; exact cut_mem hf (hA g hg)
  have hlie : lie G' = ⊥ := by
    rw [eq_bot_iff]
    intro Y hY
    obtain ⟨h1, h2⟩ := lie_autE hf hsub hY
    have := wv_lie LinearMap.id (S := G') (by
      rintro _ ⟨g, hg, rfl⟩; rw [wv_glue hf (hA g hg)]; exact h0 g hg) hY
    rw [LinearMap.id_apply] at this
    rw [← h1, this, map_zero]; exact zero_mem _
  have hfin : G'.Finite := ProductTheory.mdim_one.1 (ProductTheory.mdim_of_lie hG' (d := 0) (by
    rw [hlie]; simp))
  have hI' : MIrr G' := ProductTheory.IsMMap.irr ⟨cst f * gen (Fin 𝔤.D) K + cst ((1 - f) * 1),
    fun g => by rw [ev_add', ev_mul', ev_gen, ev_cst, ev_cst]; rfl⟩ hI
  refine hne (hf.eq_zero fun x => ad_inj ?_)
  rw [← ZK_mul_ad hf.mem, map_zero]
  refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (LinearMap.mulLeft K f)) (hsp x)
  rintro _ ⟨g, hg, rfl⟩
  have := eq_of_mirr_finite hI' hfin ⟨g, hg, rfl⟩ hG'.one
  change f * (g - 1) = 0
  change glue f g 1 = 1 at this
  rw [mul_sub, ← glue_l hf (g := g) (h := 1), this, sub_self]

end

end StrongApprox
