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

public import ThinPart.LieArith.CvGal
public import ThinPart.WeightModel.Nil

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace LieArith.Cv

open Module Finset Matrix ThinPart

noncomputable section

open Shared.Tor (cst ev_cst pr)

/-! # Rational graded elements with abelian centralizer -/

open Polynomial WeightModel LieAlgebra LieSubalgebra

section Fc
variable {K : Type} [Field K] [CharZero K] {D : ℕ}

/-- The eigenvectors of `A` with eigenvalues in `s`. -/
def eig (A : Mat D K) (s : Finset ℤ) : Set (Vec D K) := {x | ∃ z ∈ s, A *ᵥ x = (z : K) • x}

/-- The eigenvectors of `A` with eigenvalues in `s` span. -/
def Spn (A : Mat D K) (s : Finset ℤ) : Prop := Submodule.span K (eig A s) = ⊤

variable {A B C : Mat D K} {s s' : Finset ℤ}

theorem Spn.ind (h : Spn A s) {p : Vec D K → Prop} (he : ∀ z ∈ s, ∀ x, A *ᵥ x = (z : K) • x → p x)
    (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (r : K) x, p x → p (r • x))
    (x : Vec D K) : p x :=
  Submodule.span_induction (p := fun x _ => p x) (fun x (hx : ∃ z ∈ s, A *ᵥ x = (z : K) • x) => let ⟨z, hz, e⟩ := hx; he z hz x e) h0
    (fun x y _ _ => ha x y) (fun r x _ => hs r x) (h ▸ Submodule.mem_top)

theorem Spn.ext (h : Spn A s) (e : ∀ z ∈ s, ∀ x, A *ᵥ x = (z : K) • x → B *ᵥ x = C *ᵥ x) :
    B = C := mat_ext' (h.ind e (by simp) (fun x y a b => by rw [mulVec_add, mulVec_add, a, b])
      fun r x a => by rw [mulVec_smul, mulVec_smul, a])

theorem injOn_cast (s : Finset ℤ) : Set.InjOn (fun z : ℤ => (z : K)) s :=
  Int.cast_injective.injOn

/-- Functional calculus. -/
def fc (A : Mat D K) (s : Finset ℤ) (g : ℤ → K) : Mat D K :=
  aeval A (Lagrange.interpolate s (fun z : ℤ => (z : K)) g)

theorem fc_mv (g : ℤ → K) {z : ℤ} (hz : z ∈ s) {x : Vec D K} (e : A *ᵥ x = (z : K) • x) :
    fc A s g *ᵥ x = g z • x := by
  have := Module.End.aeval_apply_of_mem_apply_eq_smul (f := toLinAlgEquiv' A) (x := x)
    (p := Lagrange.interpolate s (fun z : ℤ => (z : K)) g) e
  rw [aeval_algHom_apply, Lagrange.eval_interpolate_at_node g (injOn_cast s) hz] at this
  exact this

theorem fc_comm (g : ℤ → K) (h : A * B = B * A) : fc A s g * B = B * fc A s g := by
  have hc : Commute A B := h
  unfold fc
  generalize Lagrange.interpolate s (fun z : ℤ => (z : K)) g = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, (hc.pow_left n).eq]

/-- The projection onto the eigenspace of `a`. -/
def pj (A : Mat D K) (s : Finset ℤ) (a : ℤ) : Mat D K := fc A s fun z => if z = a then 1 else 0

theorem pj_eig (h : Spn A s) (a : ℤ) (x : Vec D K) : A *ᵥ (pj A s a *ᵥ x) = (a : K) • (pj A s a *ᵥ x) := by
  rw [mulVec_mulVec, ← smul_mulVec]
  congr 1
  refine h.ext fun z hz x e => ?_
  rw [← mulVec_mulVec, smul_mulVec, pj, fc_mv _ hz e]
  split_ifs with h'
  · rw [one_smul, e, h']
  · simp

theorem pj_self (h : Spn A s) {a : ℤ} {x : Vec D K} (e : A *ᵥ x = (a : K) • x) :
    pj A s a *ᵥ x = x := by
  have : fc A s (fun z => ((z - a : ℤ) : K)⁻¹) * (A - (a : K) • 1) = 1 - pj A s a :=
    h.ext fun z hz x e => by
    rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, e, one_mulVec, ← sub_smul, mulVec_smul,
      fc_mv _ hz e, sub_mulVec, one_mulVec, pj, fc_mv _ hz e, smul_smul, ← Int.cast_sub]
    split_ifs with h'
    · simp [h']
    · rw [mul_inv_cancel₀ (Int.cast_ne_zero.2 (sub_ne_zero.2 h'))]; simp
  have := congrArg (· *ᵥ x) this
  simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, e, one_mulVec, sub_self, mulVec_zero] at this
  exact (sub_eq_zero.1 this.symm).symm

theorem sum_pj (h : Spn A s) (x : Vec D K) : ∑ a ∈ s, pj A s a *ᵥ x = x := by
  rw [← sum_mulVec]
  have : ∑ a ∈ s, pj A s a = 1 := h.ext fun z hz x e => by
    rw [sum_mulVec, one_mulVec]
    simp only [pj]
    rw [sum_congr rfl fun a _ => fc_mv _ hz e]
    simp [hz]
  rw [this, one_mulVec]

theorem Spn.i1 (h : Spn A s) : I1 (toLin' A) := fun x hx => by
  have : fc A s (fun z => (z : K)⁻¹) * A * A = A := h.ext fun z hz x e => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_smul, e, mulVec_smul, mulVec_smul, fc_mv _ hz e,
      smul_smul, smul_smul]
    by_cases h0 : (z : K) = 0
    · simp [h0]
    · rw [mul_inv_cancel_right₀ h0]
  simp only [toLin'_apply] at hx ⊢
  rw [← this, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero]

/-- A combination of commuting diagonalizable matrices. -/
theorem Spn.comb (h : Spn A s) (h' : Spn B s') (hc : A * B = B * A) :
    ∃ N : ℤ, Spn ((N : K) • A + B) ((s ×ˢ s').image fun p => N * p.1 + p.2) ∧
      ∀ x, ((N : K) • A + B) *ᵥ x = 0 → A *ᵥ x = 0 ∧ B *ᵥ x = 0 := by
  let N : ℤ := ∑ b ∈ s', |b| + 1
  have hN : ∀ a, ∀ b ∈ s', N * a + b = 0 → a = 0 ∧ b = 0 := fun a b hb e => by
    have h1 : |b| ≤ ∑ b ∈ s', |b| := single_le_sum (f := fun b => |b|) (fun _ _ => abs_nonneg _) hb
    have h2 := abs_le.1 h1
    have hN : N = ∑ b ∈ s', |b| + 1 := rfl
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · nlinarith
    · simpa using e
    · nlinarith
  have key : ∀ a b x, A *ᵥ (pj A s a *ᵥ (pj B s' b *ᵥ x)) = (a : K) • (pj A s a *ᵥ (pj B s' b *ᵥ x)) ∧
      B *ᵥ (pj A s a *ᵥ (pj B s' b *ᵥ x)) = (b : K) • (pj A s a *ᵥ (pj B s' b *ᵥ x)) :=
    fun a b x => ⟨pj_eig h a _, by
      rw [mulVec_mulVec, pj, ← fc_comm _ hc, ← mulVec_mulVec, pj_eig h', mulVec_smul]⟩
  have dec : ∀ x : Vec D K, ∑ a ∈ s, ∑ b ∈ s', pj A s a *ᵥ (pj B s' b *ᵥ x) = x := fun x => by
    simp only [← mulVec_sum, sum_pj h', sum_pj h]
  have val : ∀ a b x, ((N : K) • A + B) *ᵥ (pj A s a *ᵥ (pj B s' b *ᵥ x)) =
      ((N * a + b : ℤ) : K) • (pj A s a *ᵥ (pj B s' b *ᵥ x)) := fun a b x => by
    rw [add_mulVec, smul_mulVec, (key a b x).1, (key a b x).2, smul_smul, ← add_smul]; push_cast; rfl
  refine ⟨N, eq_top_iff.2 fun x _ => ?_, fun x hx => ?_⟩
  · rw [← dec x]
    exact Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb =>
      Submodule.subset_span ⟨_, mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩, val a b x⟩
  · have hcomm : ∀ P : Mat D K, P * A = A * P → P * B = B * P →
        P *ᵥ (((N : K) • A + B) *ᵥ x) = ((N : K) • A + B) *ᵥ (P *ᵥ x) := fun P h1 h2 => by
      rw [mulVec_mulVec, mulVec_mulVec, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
    have z0 : ∀ a b, b ∈ s' → ∀ (M : Mat D K) (m : ℤ), (m ≠ 0 → N * a + b ≠ 0) →
        M *ᵥ (pj A s a *ᵥ (pj B s' b *ᵥ x)) = (m : K) • (pj A s a *ᵥ (pj B s' b *ᵥ x)) →
        M *ᵥ (pj A s a *ᵥ (pj B s' b *ᵥ x)) = 0 := fun a b hb M m hm e => by
      rw [e]
      by_cases h0 : m = 0
      · simp [h0]
      have := hcomm (pj B s' b) (fc_comm _ hc.symm) (fc_comm _ rfl)
      rw [hx, mulVec_zero] at this
      have h3 : pj A s a * ((N : K) • A + B) = ((N : K) • A + B) * pj A s a := by
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, pj, fc_comm _ rfl, fc_comm _ hc]
      have := congrArg (pj A s a *ᵥ ·) this
      rw [mulVec_zero, mulVec_mulVec _ (pj A s a), h3, ← mulVec_mulVec, val] at this
      rw [(smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 (hm h0)), smul_zero]
    rw [← dec x, mulVec_sum, mulVec_sum]
    exact ⟨sum_eq_zero fun a _ => by
        rw [mulVec_sum]; exact sum_eq_zero fun b hb =>
          z0 a b hb A a (fun h e => h (hN a b hb e).1) (key a b x).1,
      sum_eq_zero fun a _ => by
        rw [mulVec_sum]; exact sum_eq_zero fun b hb =>
          z0 a b hb B b (fun h e => h (hN a b hb e).2) (key a b x).2⟩

theorem spn_zero : Spn (0 : Mat D K) {0} :=
  eq_top_iff.2 fun x _ => Submodule.subset_span ⟨0, by simp, by simp⟩

theorem spn_of_grd {c : Bracket D K} {h : Vec D K} (H : Grd c h) : ∃ s, Spn (ad c h) s := by
  classical
  have : ∀ i : Fin D, ∃ s : Finset ℤ, (Pi.single i 1 : Vec D K) ∈ Submodule.span K (eig (ad c h) s) :=
    fun i => by
    have hi : (Pi.single i 1 : Vec D K) ∈ Submodule.span K {x | ∃ z : ℤ, br c h x = (z : K) • x} :=
      H ▸ Submodule.mem_top
    obtain ⟨t, ht, hi⟩ := Submodule.mem_span_finite_of_mem_span hi
    choose! f hf using fun x (hx : x ∈ t) => ht hx
    exact ⟨t.image f, Submodule.span_mono (fun x hx => show ∃ z ∈ t.image f, ad c h *ᵥ x = (z : K) • x from ⟨f x, mem_image_of_mem f hx, by
      rw [ad_mulVec]; exact hf x hx⟩) hi⟩
  choose s hs using this
  refine ⟨univ.biUnion s, eq_top_iff.2 fun x _ => ?_⟩
  rw [pi_eq_sum_univ' x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.span_mono
    (fun x (hx : x ∈ eig (ad c h) (s i)) => let ⟨z, hz, e⟩ := hx; (⟨z, mem_biUnion.2 ⟨i, mem_univ _, hz⟩, e⟩ : ∃ z ∈ univ.biUnion s, ad c h *ᵥ x = (z : K) • x)) (hs i))

theorem Spn.grd {c : Bracket D K} {h : Vec D K} (H : Spn (ad c h) s) : Grd c h :=
  eq_top_iff.2 (H.ge.trans (Submodule.span_mono fun x (hx : x ∈ eig (ad c h) s) => let ⟨z, _, e⟩ := hx; (⟨z, by rwa [← ad_mulVec]⟩ : ∃ z : ℤ, br c h x = (z : K) • x)))

end Fc

section Cen
variable {K : Type} [Field K] [CharZero K] {D : ℕ} (B : SBr D K)

theorem i1_ad {h : LieOf B} {s : Finset ℤ} (H : Spn (ad B.c (LieOf.vec B h)) s) :
    I1 (LieAlgebra.ad K (LieOf B) h) := fun v hv => by
  have := H.i1 (LieOf.vec B v)
  rw [toLin'_apply, toLin'_apply, ad_mulVec, ad_mulVec] at this
  exact this hv

/-- A nonabelian centralizer contains a nonzero nilpotent element. -/
theorem exists_nil_cen (hC : CW D K) {h : Vec D K} {s : Finset ℤ} (H : Spn (ad B.c h) s)
    (hn : ¬ ∀ y z, br B.c h y = 0 → br B.c h z = 0 → br B.c y z = 0) :
    ∃ e, e ≠ 0 ∧ br B.c h e = 0 ∧ IsNilpotent (ad B.c e) := by
  by_contra! hno
  let h' : LieOf B := (LieOf.vec B).symm h
  have hI := i1_ad B (h := h') H
  have mem : ∀ y : LieOf B, y ∈ engel K h' ↔ ⁅h', y⁆ = 0 := fun y =>
    ⟨fun hy => let ⟨_, hy⟩ := (mem_engel_iff K h' y).1 hy; hI.pow hy,
      fun hy => (mem_engel_iff K h' y).2 ⟨1, by simpa using hy⟩⟩
  have hI' : ∀ x : engel K h', I1 (LieAlgebra.ad K (engel K h') x) := fun x a ha => by
    by_contra h0
    have ha' : ⁅(x : LieOf B), ⁅(x : LieOf B), (a : LieOf B)⁆⁆ = 0 := congrArg Subtype.val ha
    have hn := TauCeti.isNilpotent_ad_lie_of_lie_lie_eq_zero (K := K) ha'
    rw [LieOf.ad_eq] at hn
    exact hno _ (fun e => h0 (Subtype.ext e)) ((mem _).1 (⁅x, a⁆ : engel K h').2)
      (LieOf.isNilpotent_toLin_iff.1 hn)
  have hr : ∀ x : engel K h', Ab x → finrank K (engel K x) =
      LieAlgebra.rank (AlgebraicClosure K) (LieOf (sbr B.c B.hc)) := fun x hx => by
    have hx0 := (mem _).1 x.2
    obtain ⟨t, ht⟩ := exists_comb hI (B := LieAlgebra.ad K (LieOf B) (x : LieOf B)) fun v => by
      simp [leibniz_lie h' (x : LieOf B) v, hx0]
    let w : LieOf B := h' + t • (x : LieOf B)
    have hw : ∀ v : LieOf B, ⁅w, v⁆ = 0 ↔ ⁅h', v⁆ = 0 ∧ ⁅(x : LieOf B), v⁆ = 0 := fun v => by
      rw [add_lie, smul_lie]; exact ht v
    have hIw : I1 (LieAlgebra.ad K (LieOf B) w) := fun v hv => by
      have h1 : ⁅h', ⁅w, v⁆⁆ = 0 := ((hw _).1 hv).1
      have h2 : ⁅h', v⁆ = 0 := hI v ((hw _).1 (by
        rw [← h1]
        change ⁅h' + t • (x : LieOf B), ⁅h', v⁆⁆ = ⁅h', ⁅h' + t • (x : LieOf B), v⁆⁆
        simp [leibniz_lie h' (x : LieOf B) v, hx0])).1
      have h3 : ⁅(x : LieOf B), ⁅h' + t • (x : LieOf B), v⁆⁆ = 0 := ((hw _).1 hv).2
      rw [add_lie, h2, zero_add, smul_lie, lie_smul] at h3
      refine (hw v).2 ⟨h2, ?_⟩
      by_cases t0 : t = 0
      · exact ((hw v).1 (by
          change ⁅h' + t • (x : LieOf B), _⁆ = 0
          rw [add_lie, smul_lie, t0, zero_smul, h2, add_zero])).2
      exact congrArg Subtype.val (hI' x ⟨v, (mem v).2 h2⟩
        (Subtype.ext ((smul_eq_zero.1 h3).resolve_left t0)))
    have hmap : (engel K x).toSubmodule.map (engel K h').toSubmodule.subtype =
        (engel K w).toSubmodule := by
      ext z
      rw [mem_toSubmodule, show z ∈ engel K w ↔ ⁅w, z⁆ = 0 from
        ⟨fun hz => let ⟨_, hz⟩ := (mem_engel_iff K w z).1 hz; hIw.pow hz,
          fun hz => (mem_engel_iff K w z).2 ⟨1, by simpa using hz⟩⟩, hw]
      exact ⟨fun ⟨z, hz, e⟩ => e ▸ ⟨(mem _).1 z.2, congrArg Subtype.val ((mem_engel' hI').1 hz)⟩,
        fun hz => ⟨⟨z, (mem _).2 hz.1⟩, (mem_engel' hI').2 (Subtype.ext hz.2), rfl⟩⟩
    refine ((Submodule.finrank_map_subtype_eq _ _).symm.trans
      (congrArg (fun S : Submodule K (LieOf B) => finrank K S) hmap)).trans ?_
    refine rank_of_ab B (LieOf.vec B w) (fun v hv => ?_) fun y z hy hz => ?_
    · rw [toLin'_apply, toLin'_apply, ad_mulVec, ad_mulVec] at hv
      rw [toLin'_apply, ad_mulVec]; exact hIw v hv
    · obtain ⟨y1, y2⟩ := (hw y).1 hy
      obtain ⟨z1, z2⟩ := (hw z).1 hz
      exact congrArg Subtype.val (hx ⟨y, (mem y).2 y1⟩ ⟨z, (mem z).2 z1⟩ (Subtype.ext y2)
        (Subtype.ext z2))
  exact hn fun y z hy hz => congrArg Subtype.val (ab_of_cw hI'
    ((cwe_of_cw hC).sub (W := engel K h') (engel K h').toSubmodule.subtype
      (Submodule.ker_subtype _)) hr _ 0 rfl ⟨y, (mem y).2 hy⟩ ⟨z, (mem z).2 hz⟩
      (zero_lie _) (zero_lie _))

/-- The dimension of the centralizer. -/
def nul (c : Bracket D K) (h : Vec D K) : ℕ := finrank K (LinearMap.ker (toLin' (ad c h)))

theorem ad_comm_of {c : Bracket D K} (hc : IsSemisimple c) {x y : Vec D K} (h : br c x y = 0) :
    ad c x * ad c y = ad c y * ad c x := by rw [← sub_eq_zero, ← ad_br hc, h, ad_zero]

theorem grd_of_neu {c : Bracket D K} (hc : IsSemisimple c) {e h : Vec D K}
    (he : IsNilpotent (ad c e)) (h0 : e ≠ 0) (H : Neu c e h) : Grd c h := by
  let B : SBr D K := ⟨c, hc⟩
  obtain ⟨H1, y, H2⟩ := H
  have hh : h ≠ 0 := by
    rintro rfl
    rw [br_zero_left] at H1
    exact h0 ((smul_eq_zero.1 H1.symm).resolve_left two_ne_zero)
  obtain ⟨f, T, -⟩ := TauCeti.existsUnique_isSl2Triple_of_isNilpotent_ad (K := K)
    (e := (LieOf.vec B).symm e) (h := (LieOf.vec B).symm h)
    (by rw [LieOf.ad_eq]; exact he.map _) (show br c h e = (2 : ℕ) • e from H1.trans (two_nsmul' e).symm) ⟨y, H2⟩ hh
  have := TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (K := K) (M := LieOf B) T
  rw [Grd, eq_top_iff]
  intro m _
  have hm : ((LieOf.vec B).symm m) ∈ ⨆ z : ℤ,
      (LieModule.toEnd K (LieOf B) (LieOf B) ((LieOf.vec B).symm h)).eigenspace (z : K) :=
    this ▸ Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := fun m : LieOf B =>
    LieOf.vec B m ∈ Submodule.span K _) hm
    (fun z m hm => Submodule.subset_span ⟨z, Module.End.mem_eigenspace_iff.1 hm⟩) (zero_mem _)
    fun _ _ => add_mem

/-- A graded element whose centralizer is abelian. -/
theorem exists_max (hC : CW D K) : ∃ h, ∃ s, Spn (ad B.c h) s ∧
    ∀ y z, br B.c h y = 0 → br B.c h z = 0 → br B.c y z = 0 := by
  classical
  have ex : ∃ n, ∃ h, ∃ s, Spn (ad B.c h) s ∧ nul B.c h = n :=
    ⟨_, 0, {0}, by rw [ad_zero]; exact spn_zero, rfl⟩
  obtain ⟨h, s, H, hn⟩ := Nat.find_spec ex
  refine ⟨h, s, H, by_contra fun hab => ?_⟩
  obtain ⟨e, h0, he, hnil⟩ := exists_nil_cen B hC H hab
  obtain ⟨g, g1, y, g2⟩ := exists_neu B.hc hnil h0
  have hc := ad_comm_of B.hc he
  let π := pj (ad B.c h) s 0
  have hπ : ∀ x, π *ᵥ br B.c e x = br B.c e (π *ᵥ x) := fun x => by
    rw [← ad_mulVec, ← ad_mulVec, mulVec_mulVec, mulVec_mulVec, show π * ad B.c e = ad B.c e * π from fc_comm _ hc]
  have he0 : ad B.c h *ᵥ e = ((0 : ℤ) : K) • e := by rw [ad_mulVec, he]; simp
  have g3 : Neu B.c e (π *ᵥ g) := ⟨by
    rw [br_swap B.hc, ← hπ, br_swap B.hc, g1, mulVec_neg, neg_neg, mulVec_smul, pj_self H he0],
    π *ᵥ y, by rw [← hπ, g2]⟩
  obtain ⟨s', H'⟩ := spn_of_grd (grd_of_neu B.hc hnil h0 g3)
  have hg : br B.c h (π *ᵥ g) = 0 := by rw [← ad_mulVec, pj_eig H]; simp
  obtain ⟨N, H2, H3⟩ := H.comb H' (ad_comm_of B.hc hg)
  rw [← ad_smul, ← ad_add] at H2 H3
  refine Nat.find_min ex (m := nul B.c ((N : K) • h + π *ᵥ g)) ?_ ⟨_, _, H2, rfl⟩
  rw [← hn]
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx => (H3 x hx).1) fun eq => ?_)
  have : e ∈ LinearMap.ker (toLin' (ad B.c h)) := by
    rw [LinearMap.mem_ker, toLin'_apply, ad_mulVec, he]
  rw [← eq] at this
  have := (H3 e this).2
  rw [ad_mulVec, g3.1] at this
  exact h0 ((smul_eq_zero.1 this).resolve_left two_ne_zero)

end Cen

end

end LieArith.Cv
