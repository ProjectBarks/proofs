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

public import SuperApproximation.Setup.AdSys

/-!
# The Lie algebra of a perfect group is perfect

Products of commutators with fixed second arguments have differentials in the derived
algebra, so their images have dimension at most that of the derived algebra.
-/

@[expose] public section

set_option linter.all false

open MvPolynomial Module SuperApproximation Shared Shared.Dim
open ProductTheory (ev MVan mdir tan lie dd co ofCo cs IsTan dir Van gen cst)
open scoped commutatorElement Pointwise

namespace ModelSetup

noncomputable section

/-! ### Tangent vectors dual to given functions -/

/-- If `f` is algebraically independent on `S`, some point of `S` has tangent vectors dual
to the differentials of `f`. -/
theorem exists_tan_dual {σ K : Type} [Field K] [Fintype σ] [CharZero K] {S : Set (σ → K)}
    (hS : Irr S) {d : ℕ} (f : Fin d → MvPolynomial σ K)
    (hf : ∀ Q : MvPolynomial (Fin d) K, Q ≠ 0 →
      ∃ s ∈ S, eval (fun i => eval s (f i)) Q ≠ 0) :
    ∃ s ∈ S, ∃ (v : Fin d → σ → K) (c : K), c ≠ 0 ∧
      (∀ k, IsTan S s (v k)) ∧ ∀ k l, dir s (v k) (f l) = if k = l then c else 0 := by
  classical
  have := Geo'.isPrime_VI_of_irr hS
  let I := Geo'.VanishingIdealOfSet S
  let A := MvPolynomial σ K ⧸ I
  let F := FractionRing A
  let q : MvPolynomial σ K →ₐ[K] F := (IsScalarTower.toAlgHom K A F).comp (Ideal.Quotient.mkₐ K I)
  have hq : ∀ P, q P = 0 ↔ Van S P := fun P => by
    change algebraMap A F (Ideal.Quotient.mk I P) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A F), Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hqa : ∀ P, aeval (fun i => q (X i)) P = q P := fun P => by
    have : aeval (fun i => q (X i)) = q := MvPolynomial.algHom_ext fun i => aeval_X _ i
    rw [this]
  have hind : AlgebraicIndependent K fun i => q (f i) := by
    have h0 : AlgebraicIndependent K fun i => Ideal.Quotient.mkₐ K I (f i) := by
      by_contra h
      obtain ⟨Q, hQ, H⟩ := (Geo'.indep_iff S f).2 h
      obtain ⟨s, hs, hne⟩ := hf Q hQ
      exact hne (H s hs)
    exact h0.map' (f := IsScalarTower.toAlgHom K A F) (IsFractionRing.injective A F)
  choose D hD using fun k : Fin d =>
    ProductTheory.exists_der hind fun l => if k = l then (1 : F) else 0
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A)
    fun ki : Fin d × σ => D ki.1 (q (X ki.2))
  choose a ha using hb
  choose u hu using fun ki => Ideal.Quotient.mk_surjective (a ki)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (b : A)
  have hqc : q c = algebraMap A F b := by
    change algebraMap A F (Ideal.Quotient.mk I c) = _; rw [hc]
  have hqu : ∀ k i, q (u (k, i)) = q c * D k (q (X i)) := fun k i => by
    change algebraMap A F (Ideal.Quotient.mk I (u (k, i))) = _
    rw [hu, ha, hqc, Algebra.smul_def]
  have hkey : ∀ k P, q (dd (RingHom.id _) (fun i => u (k, i)) P) = q c * D k (q P) := fun k P => by
    rw [← hqa P, ProductTheory.dd_derivation, ← ProductTheory.dd_smul]
    have := ProductTheory.dd_map (RingHom.id _) (fun i => u (k, i)) q.toRingHom P
    refine this.trans ?_
    have e : (aeval fun i => q (X i)).toRingHom = q.toRingHom := RingHom.ext hqa
    rw [e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hqu]
    rfl
  have hc0 : ¬ Van S c := fun h => nonZeroDivisors.coe_ne_zero b
    ((map_eq_zero_iff _ (IsFractionRing.injective A F)).1 (hqc ▸ (hq c).2 h))
  unfold Van at hc0
  push Not at hc0
  obtain ⟨s, hs, hcs⟩ := hc0
  have hdir' : ∀ k P, dir s (fun i => eval s (u (k, i))) P =
      eval s (dd (RingHom.id _) (fun i => u (k, i)) P) := fun k P =>
    (ProductTheory.dd_map (RingHom.id _) (fun i => u (k, i)) (eval s) P).symm
  refine ⟨s, hs, fun k i => eval s (u (k, i)), eval s c, hcs, fun k P hP => ?_, fun k l => ?_⟩
  · rw [hdir']
    exact (hq _).1 (by rw [hkey, (hq P).2 hP, map_zero, mul_zero]) s hs
  · rw [hdir']
    split_ifs with h
    · have := (hq (dd (RingHom.id _) (fun i => u (k, i)) (f l) - c)).1
        (by rw [map_sub, hkey, hD, if_pos h, mul_one, sub_self]) s hs
      rwa [map_sub, sub_eq_zero] at this
    · exact (hq _).1 (by rw [hkey, hD, if_neg h, mul_zero]) s hs

/-! ### Polynomial matrices and their derivatives -/

variable {d : ℕ}

/-- A matrix of polynomials. -/
abbrev PM (σ : Type) (d : ℕ) := Matrix (Fin d) (Fin d) (MvPolynomial σ Qbar)

section PM
variable {σ τ : Type} [Fintype σ]

/-- The value of a polynomial matrix. -/
def pmv (M : PM σ d) (s : σ → Qbar) : MB d := M.map (eval s)

/-- The derivative of a polynomial matrix. -/
def pmd (M : PM σ d) (s v : σ → Qbar) : MB d := M.map (dir s v)

theorem pmv_mul (M N : PM σ d) (s : σ → Qbar) : pmv (M * N) s = pmv M s * pmv N s :=
  Matrix.map_mul

theorem pmd_mul (M N : PM σ d) (s v : σ → Qbar) :
    pmd (M * N) s v = pmd M s v * pmv N s + pmv M s * pmd N s v := by
  ext i j
  simp only [pmd, pmv, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, dir,
    ProductTheory.dd_sum, ProductTheory.dd_mul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem pmv_cst (a : MB d) (s : σ → Qbar) : pmv (cst a) s = a := by
  ext i j; simp [pmv, cst]

theorem pmd_cst (a : MB d) (s v : σ → Qbar) : pmd (cst a) s v = 0 := by
  ext i j; simp [pmd, cst, dir]

theorem pmv_rename (e : σ → τ) [Fintype τ] (M : PM σ d) (s : τ → Qbar) :
    pmv (M.map (rename e)) s = pmv M (s ∘ e) := by
  ext i j; simp [pmv, eval_rename]

theorem dir_rename (e : σ → τ) [Fintype τ] (s v : τ → Qbar) (P : MvPolynomial σ Qbar) :
    dir s v (rename e P) = dir (s ∘ e) (v ∘ e) P := by
  rw [rename_eq_aeval, dir, ProductTheory.dd_aeval]
  have : (eval s).comp (aeval (R := Qbar) (X ∘ e)).toRingHom = eval (s ∘ e) :=
    RingHom.ext fun Q => by
      change eval s (aeval (X ∘ e) Q) = _
      rw [← rename_eq_aeval, eval_rename]
  rw [this]; simp [dir]; rfl

theorem pmd_rename (e : σ → τ) [Fintype τ] (M : PM σ d) (s v : τ → Qbar) :
    pmd (M.map (rename e)) s v = pmd M (s ∘ e) (v ∘ e) := by
  ext i j; simp [pmd, dir_rename]

theorem isTan_comp {S : Set (σ → Qbar)} {T : Set (τ → Qbar)} [Fintype τ] (e : σ → τ)
    (h : ∀ t ∈ T, t ∘ e ∈ S) {s v : τ → Qbar} (hv : IsTan T s v) : IsTan S (s ∘ e) (v ∘ e) :=
  fun P hP => by
    rw [← dir_rename]
    exact hv _ fun t ht => by rw [eval_rename]; exact hP _ (h t ht)

end PM

/-! ### Parametrized sets with controlled differentials -/

/-- `T` is the image of an irreducible set under a polynomial map whose left-invariant
differential lies in `W`. -/
def Param (W : Submodule Qbar (MB d)) (T : Set (GB d)) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (S : Set (σ → Qbar)) (M : PM σ d), Irr S ∧
    (∀ s ∈ S, ∃ g ∈ T, pmv M s = g) ∧ (∀ g ∈ T, ∃ s ∈ S, pmv M s = g) ∧
    ∀ s ∈ S, ∀ v, IsTan S s v → ∀ g : GB d, pmv M s = g →
      ((g⁻¹ : GB d) : MB d) * pmd M s v ∈ W

/-- The matrices of a set of group elements. -/
def mset (T : Set (GB d)) : Set (MB d) := (fun g : GB d => (g : MB d)) '' T

variable {W : Submodule Qbar (MB d)} {T T' : Set (GB d)}

theorem image_pmap_eq {σ : Type} [Fintype σ] {S : Set (σ → Qbar)} {M : PM σ d}
    (h1 : ∀ s ∈ S, ∃ g ∈ T, pmv M s = g) (h2 : ∀ g ∈ T, ∃ s ∈ S, pmv M s = g) :
    pmap (co M) '' S = cs (mset T) := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨g, hg, e⟩ := h1 s hs
    exact ⟨g, hg, e.symm⟩
  · rintro ⟨g, hg, e⟩
    obtain ⟨s, hs, e'⟩ := h2 g hg
    exact ⟨s, hs, congrArg co (e'.trans e)⟩

theorem Param.irr (h : Param W T) : ProductTheory.MIrr (mset T) := by
  obtain ⟨σ, _, S, M, hS, h1, h2, -⟩ := h
  rw [ProductTheory.MIrr, ← image_pmap_eq h1 h2]
  exact Geo'.image_irr _ hS

theorem Param.dim (h : Param W T) : ProductTheory.MDim (mset T) (finrank Qbar W + 1) := by
  obtain ⟨σ, _, S, M, hS, h1, h2, h3⟩ := h
  rw [ProductTheory.MDim, ← image_pmap_eq h1 h2]
  intro f
  by_contra hf
  push Not at hf
  obtain ⟨s, hs, v, c, hc, hv, hd⟩ := exists_tan_dual hS (fun l => aeval (co M) (f l))
    fun Q hQ => by
      obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := hf Q hQ
      exact ⟨s, hs, by simpa only [Geo'.ev_pmap] using h⟩
  obtain ⟨g, -, hg⟩ := h1 s hs
  let w : Fin (finrank Qbar W + 1) → W := fun k => ⟨_, h3 s hs (v k) (hv k) g hg⟩
  have hdir : ∀ k l, mdir (g : MB d) ((g : MB d) * w k) (f l) = if k = l then c else 0 := by
    intro k l
    rw [← hd k l]
    change mdir _ ((g : MB d) * (((g⁻¹ : GB d) : MB d) * pmd M s (v k))) _ = _
    rw [← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul, ← hg, dir, ProductTheory.dd_aeval]
    have e : (eval s).comp (aeval (R := Qbar) (co M)).toRingHom = eval (co (pmv M s)) :=
      RingHom.ext fun Q => Geo'.ev_aeval s (co M) Q
    rw [e]; rfl
  have hw : LinearIndependent Qbar w := Fintype.linearIndependent_iff.2 fun a ha l => by
    have h0 : ∑ k, a k • ((g : MB d) * w k) = 0 := by
      have := congrArg (fun z : W => (g : MB d) * z) ha
      simpa [Matrix.mul_sum] using this
    have : ∑ k, a k * mdir (g : MB d) ((g : MB d) * w k) (f l) =
        mdir (g : MB d) (∑ k, a k • ((g : MB d) * w k)) (f l) := by
      simp only [mdir, dir, dd, co, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simp only [hdir, h0, ProductTheory.mdir_zero] at this
    simpa [hc] using this
  have := hw.fintype_card_le_finrank
  simp at this

theorem Param.mul (hW : ∀ g ∈ T', ∀ w ∈ W, Ad g⁻¹ w ∈ W) (h : Param W T) (h' : Param W T') :
    Param W (T * T') := by
  obtain ⟨σ, _, S, M, hS, h1, h2, h3⟩ := h
  obtain ⟨τ, _, S', M', hS', h1', h2', h3'⟩ := h'
  refine ⟨σ ⊕ τ, inferInstance, productSet S S', M.map (rename Sum.inl) * M'.map (rename Sum.inr),
    Geo'.prod_irr hS hS', fun s hs => ?_, ?_, fun s hs v hv g hg => ?_⟩
  · obtain ⟨a, ha, e⟩ := h1 _ hs.1
    obtain ⟨b, hb, e'⟩ := h1' _ hs.2
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by rw [pmv_mul, pmv_rename, pmv_rename, e, e']; rfl⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨s, hs, e⟩ := h2 a ha
    obtain ⟨t, ht, e'⟩ := h2' b hb
    exact ⟨Sum.elim s t, ⟨hs, ht⟩, by
      rw [pmv_mul, pmv_rename, pmv_rename]; simp [e, e']⟩
  · obtain ⟨a, ha, e⟩ := h1 _ hs.1
    obtain ⟨b, hb, e'⟩ := h1' _ hs.2
    rw [pmv_mul, pmv_rename, pmv_rename, e, e'] at hg
    obtain rfl : a * b = g := Units.ext hg
    rw [pmd_mul, pmd_rename, pmd_rename, pmv_rename, pmv_rename, e, e']
    have i1 := hW b hb _ (h3 _ hs.1 _ (isTan_comp (S := S) Sum.inl (fun t (ht : t ∈ productSet S S') => ht.1) hv) a e)
    have i2 := h3' _ hs.2 _ (isTan_comp (S := S') Sum.inr (fun t (ht : t ∈ productSet S S') => ht.2) hv) b e'
    convert add_mem i1 i2 using 1
    simp only [Ad, inv_inv, mul_inv_rev, Units.val_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((a⁻¹ : GB d) : MB d) (a : MB d), val_inv_mul, Matrix.one_mul]

theorem param_one : Param W ({1} : Set (GB d)) := by
  refine ⟨Empty, inferInstance, Set.univ, cst 1, Geo'.irr_univ, fun s _ => ⟨1, rfl, ?_⟩,
    ?_, fun s _ v _ g _ => ?_⟩
  · rw [pmv_cst]; rfl
  · rintro g rfl; exact ⟨Empty.elim, trivial, by rw [pmv_cst]; rfl⟩
  · rw [pmd_cst, Matrix.mul_zero]; exact zero_mem _

/-! ### Commutators -/

variable {H : Subgroup (GB d)}

/-- `W` contains the displacements of the Lie algebra under conjugation. -/
structure AdDisp (H : Subgroup (GB d)) (W : Submodule Qbar (MB d)) : Prop where
  disp : ∀ g ∈ H, ∀ x ∈ lieG H, Ad g x - x ∈ W
  stab : ∀ g ∈ H, ∀ w ∈ W, Ad g w ∈ W

theorem param_comm (hi : ZariskiIrreducible (H : Set (GB d)))
    (hdet : ∀ g ∈ H, (g : MB d).det = 1) (hW : AdDisp H W) {b : GB d} (hb : b ∈ H) :
    Param W ((fun x => ⁅x, b⁆) '' (H : Set (GB d))) := by
  let G : PM (Fin d × Fin d) d := gen (Fin d) Qbar
  let G' : PM (Fin d × Fin d) d := G.adjugate
  let M : PM (Fin d × Fin d) d := G * cst (b : MB d) * G' * cst ((b⁻¹ : GB d) : MB d)
  have hG : ∀ x : GB d, pmv G (co (x : MB d)) = x := fun x => ProductTheory.ev_gen _
  have hG' : ∀ x ∈ H, pmv G' (co (x : MB d)) = ((x⁻¹ : GB d) : MB d) := fun x hx => by
    have : pmv G' (co (x : MB d)) = (pmv G (co (x : MB d))).adjugate := map_adj _ _
    rw [this, hG]
    refine ProductTheory.inv_unique ?_ (val_mul_inv x)
    rw [Matrix.mul_adjugate, hdet x hx, one_smul]
  have hM : ∀ x ∈ H, pmv M (co (x : MB d)) = ((⁅x, b⁆ : GB d) : MB d) := fun x hx => by
    simp only [M, pmv_mul, pmv_cst, hG, hG' x hx]; rfl
  refine ⟨Fin d × Fin d, inferInstance, cs (ms H), M, mirr hi, ?_, ?_, ?_⟩
  · rintro s ⟨x, hx, e⟩
    obtain rfl : co (x : MB d) = s := congrArg co e
    exact ⟨_, ⟨x, hx, rfl⟩, hM x hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, mem_ms hx, hM x hx⟩
  rintro s ⟨x, hx, e⟩ v hv g hg
  obtain rfl : co (x : MB d) = s := congrArg co e
  rw [hM x hx] at hg
  obtain rfl := Units.ext hg
  have hV : pmd G (co (x : MB d)) v = ofCo v := by
    ext i j; exact ProductTheory.dd_X _ _ (i, j)
  have hu : ((x⁻¹ : GB d) : MB d) * ofCo v ∈ lieG H :=
    ProductTheory.lie_of_tan (mgrp H) (mem_ms (inv_mem hx)) (val_inv_mul x) (g := (x : MB d)) (v := ofCo v) fun P hP => hv P (ProductTheory.mvan_iff.2 hP)
  have hinv : ofCo v * ((x⁻¹ : GB d) : MB d) + (x : MB d) * pmd G' (co (x : MB d)) v = 0 := by
    rw [← hV, ← hG' x hx]
    nth_rw 3 [← hG x]
    rw [← pmd_mul]
    ext i j
    have := hv ((G * G') i j - (cst (1 : MB d) : PM _ d) i j) (by
      rintro t ⟨y, hy, e⟩
      obtain rfl : co (y : MB d) = t := congrArg co e
      have : pmv (G * G') (co (y : MB d)) = 1 := by rw [pmv_mul, hG, hG' y hy, val_mul_inv]
      rw [map_sub, sub_eq_zero]
      exact (congrFun (congrFun this i) j).trans (by simp [cst]))
    simpa [pmd, dir, dd, cst, mul_sub, Finset.sum_sub_distrib] using this
  set u := ((x⁻¹ : GB d) : MB d) * ofCo v with hu'
  have hv1 : ofCo v = (x : MB d) * u := by
    rw [hu', ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  have hv2 : pmd G' (co (x : MB d)) v = -(u * ((x⁻¹ : GB d) : MB d)) := by
    have := congrArg (((x⁻¹ : GB d) : MB d) * ·) hinv
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, val_inv_mul,
      Matrix.one_mul] at this
    exact eq_neg_of_add_eq_zero_right this
  have := hW.stab _ (mul_mem hb hx) _ (hW.disp _ (inv_mem hb) u hu)
  convert this using 1
  simp only [M, pmd_mul, pmv_mul, pmv_cst, pmd_cst, hG, hG' x hx, hV, hv2, Matrix.mul_zero,
    add_zero]
  rw [hv1, commutatorElement_def]
  simp only [Ad, mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
    sub_eq_add_neg]
  simp only [← Matrix.mul_assoc ((x⁻¹ : GB d) : MB d) (x : MB d), val_inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc ((b⁻¹ : GB d) : MB d) (b : MB d)]

/-! ### A maximal product of commutators -/

/-- Some product of commutator sets is dense in the derived group. -/
theorem exists_param_dense (hi : ZariskiIrreducible (H : Set (GB d)))
    (hdet : ∀ g ∈ H, (g : MB d).det = 1) (hW : AdDisp H W) :
    ∃ T, Param W T ∧ ms (der H) ⊆ ProductTheory.mcl (mset T) := by
  classical
  let P : ℕ → Prop := fun a => ∃ T : Set (GB d), Param W T ∧ 1 ∈ T ∧ T ⊆ H ∧
    ¬ ProductTheory.MDim (mset T) a
  let N := finrank Qbar W + 1
  have hP0 : P 0 := ⟨{1}, param_one, rfl, by simpa using H.one_mem,
    fun h => (Set.image_nonempty.2 ⟨1, rfl⟩).ne_empty (ProductTheory.mdim_zero.1 h)⟩
  obtain ⟨T, hT, h1, hTH, ha⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hP0
  set a := Nat.findGreatest P N
  have hmax : ∀ T' : Set (GB d), Param W T' → 1 ∈ T' → T' ⊆ H →
      ProductTheory.MDim (mset T') (a + 1) := fun T' h h1 h2 => by
    by_contra hn
    have hlt : a + 1 < N := by
      by_contra hle; exact hn (h.dim.mono subset_rfl (by omega))
    exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self a) hlt.le ⟨T', h, h1, h2, hn⟩
  have hstep : ∀ x ∈ H, ∀ b ∈ H, ∀ y ∈ ProductTheory.mcl (mset T),
      ((⁅x, b⁆ : GB d) : MB d) * y ∈ ProductTheory.mcl (mset T) := by
    intro x hx b hb y hy
    let C := (fun x => ⁅x, b⁆) '' (H : Set (GB d))
    have hC : Param W (C * T) := (param_comm hi hdet hW hb).mul (fun g hg w hw =>
      hW.stab _ (inv_mem (hTH hg)) w hw) hT
    have hsub : T ⊆ C * T := fun t ht => ⟨1, ⟨1, H.one_mem, by simp⟩, t, ht, one_mul t⟩
    have hCH : C * T ⊆ H := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, t, ht, rfl⟩
      exact mul_mem (mul_mem (mul_mem hz hb) (inv_mem hz)) (inv_mem hb) |> fun h => mul_mem h (hTH ht)
    have hdense : ProductTheory.mcl (mset (C * T)) ⊆ ProductTheory.mcl (mset T) :=
      ProductTheory.mcl_sub_of_dim ((Set.image_mono hsub).trans (ProductTheory.sub_mcl _)) hC.irr
        (hmax _ hC (hsub h1) hCH) ha
    exact hdense ((ProductTheory.isMMap_mulL _).cl (S := mset T) (T := mset (C * T)) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ProductTheory.sub_mcl _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, t, ht, rfl⟩, rfl⟩) hy)
  let K : Subgroup (GB d) :=
    { carrier := {g | (∀ y ∈ ProductTheory.mcl (mset T), (g : MB d) * y ∈ ProductTheory.mcl (mset T)) ∧
        ∀ y ∈ ProductTheory.mcl (mset T), ((g⁻¹ : GB d) : MB d) * y ∈ ProductTheory.mcl (mset T)}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh => ⟨fun y hy => by
          rw [Units.val_mul, Matrix.mul_assoc]; exact hg.1 _ (hh.1 y hy), fun y hy => by
          rw [mul_inv_rev, Units.val_mul, Matrix.mul_assoc]; exact hh.2 _ (hg.2 y hy)⟩
      inv_mem' := fun {g} hg => ⟨hg.2, by rw [inv_inv]; exact hg.1⟩ }
  have hK : ⁅H, H⁆ ≤ K := Subgroup.commutator_le.2 fun x hx b hb =>
    ⟨hstep x hx b hb, by rw [commutatorElement_inv]; exact hstep b hb x hx⟩
  refine ⟨T, hT, ?_⟩
  have : ms ⁅H, H⁆ ⊆ ProductTheory.mcl (mset T) := by
    rintro _ ⟨g, hg, rfl⟩
    simpa using (hK hg).1 1 (ProductTheory.sub_mcl _ ⟨1, h1, rfl⟩)
  rintro _ ⟨g, hg, rfl⟩ P hP
  exact hg P fun z hz => this (mem_ms hz) P hP

/-! ### The derived algebra -/

/-- The span of brackets of elements of `A`. -/
def brSpan {K : Type} [Field K] (A : Submodule K (Matrix (Fin d) (Fin d) K)) :
    Submodule K (Matrix (Fin d) (Fin d) K) :=
  Submodule.span K {z | ∃ x ∈ A, ∃ y ∈ A, z = x * y - y * x}

theorem mem_brSpan {K : Type} [Field K] {A : Submodule K (Matrix (Fin d) (Fin d) K)}
    {x y : Matrix (Fin d) (Fin d) K} (hx : x ∈ A) (hy : y ∈ A) : x * y - y * x ∈ brSpan A :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem brSpan_le {K : Type} [Field K] {A B : Submodule K (Matrix (Fin d) (Fin d) K)}
    (h : ∀ x ∈ A, ∀ y ∈ A, x * y - y * x ∈ B) : brSpan A ≤ B :=
  Submodule.span_le.2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)

theorem adDisp_brSpan (hH : ZClosed (H : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d))) : AdDisp H (brSpan (lieG H)) := by
  have hle : brSpan (lieG H) ≤ lieG H := brSpan_le fun x hx y hy => br_mem hx hy
  have h : H ≤ transp H (lieG H) (brSpan (lieG H)) hle :=
    le_of_lieG_le (zclosed_transp hH) hi transp_le fun y hy =>
      (mem_lieG_transp hH).2 ⟨hy, fun w hw => mem_brSpan hy hw⟩
  exact ⟨fun g hg x hx => (h hg).2 x hx, fun g hg w hw =>
    Ad_mem_of_ideal hH hi (fun y hy w hw => mem_brSpan hy (hle hw)) hg hw⟩

/-- The Lie algebra of a connected perfect group of determinant one is perfect. -/
theorem lieG_le_brSpan (hH : ZClosed (H : Set (GB d)))
    (hi : ZariskiIrreducible (H : Set (GB d))) (hdet : ∀ g ∈ H, (g : MB d).det = 1)
    (hp : H ≤ der H) : lieG H ≤ brSpan (lieG H) := by
  obtain ⟨T, hT, hsub⟩ := exists_param_dense hi hdet (adDisp_brSpan hH hi)
  by_contra hn
  have hle : brSpan (lieG H) ≤ lieG H := brSpan_le fun x hx y hy => br_mem hx hy
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hn)
  exact ProductTheory.not_mdim_of_lie (mgrp H) _ le_rfl hlt (hT.dim.cl.mono ((ms_mono hp).trans hsub) le_rfl)

/-- The rational Lie algebra of a group with connected perfect closure is perfect. -/
theorem lieQ_le_brSpan {Γ : Subgroup (GL (Fin d) ℚ)} (hc : ConnPerfect Γ) :
    lieQ Γ ≤ brSpan (lieQ Γ) := by
  have hp : zclG (bar Γ) ≤ der (zclG (bar Γ)) := (isPerfect_iff_der (zclosed_zclG _)).1 hc.2
  have hdet : ∀ g ∈ zclG (bar Γ), (g : MB d).det = 1 := fun g hg =>
    det_eq_one_bar (Γ := zclG (bar Γ))
      (by rw [show zclG (zclG (bar Γ)) = zclG (bar Γ) from
        le_antisymm (zclG_le (zclosed_zclG _) le_rfl) (le_zclG _)]; exact hc.2) hg
  have := lieG_le_brSpan (zclosed_zclG _) (zirr_of_connPerfect hc) hdet hp
  rw [lieG_zclG_bar] at this
  intro x hx
  exact mb_mem_extB_iff.1 (brSpan_le (fun a ha b hb =>
    br_mem_extB (fun x hx y hy => mem_brSpan hx hy) ha hb) (this (mb_mem_extB hx)))

end

end ModelSetup
