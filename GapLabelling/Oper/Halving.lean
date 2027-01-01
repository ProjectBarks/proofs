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

public import GapLabelling.Oper.Amp

@[expose] public section

section
/-!
# Halving the index by a complex structure and a conjugation

`AntiInv E` is a conjugate-linear isometric involution of `E`; `c.op T = c T c`.
`Φ.Conj` is such an involution preserving `Loc`, `Mult`, the Hilbert–Schmidt class and the
trace. `plusEig p J` is the projection onto the `+i` eigenspace of a complex structure `J`
on `p`. If `c` commutes with `D`, `J₀`, `J₁`, `p`, `q` and `J₁ D - D J₀` is trace class,
the restriction of `D` to the `+i` eigenspaces has index `ind D / 2`.
`stdConj` is the standard conjugation on the standard frame.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace GapLabelling.Oper

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

/-- A conjugate-linear isometric involution. -/
structure AntiInv (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  toFun : E →L⋆[ℂ] E
  invol : ∀ x, toFun (toFun x) = x
  norm_map : ∀ x, ‖toFun x‖ = ‖x‖

namespace AntiInv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (c : AntiInv E)

/-- Conjugation of an operator: `c T c`. -/
def op (T : E →L[ℂ] E) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => c.toFun (T (c.toFun x))
      map_add' := fun x y => by simp
      map_smul' := fun r x => by simp } ‖T‖ fun x => by
    change ‖c.toFun (T (c.toFun x))‖ ≤ _
    rw [c.norm_map, ← c.norm_map x]; exact T.le_opNorm _

@[simp] theorem op_apply (T : E →L[ℂ] E) (x : E) : c.op T x = c.toFun (T (c.toFun x)) := rfl

@[simp] theorem op_op (T : E →L[ℂ] E) : c.op (c.op T) = T := by ext1 x; simp [c.invol]
@[simp] theorem op_mul (S T : E →L[ℂ] E) : c.op (S * T) = c.op S * c.op T := by
  ext1 x; simp [c.invol]
@[simp] theorem op_add (S T : E →L[ℂ] E) : c.op (S + T) = c.op S + c.op T := by ext1 x; simp
@[simp] theorem op_sub (S T : E →L[ℂ] E) : c.op (S - T) = c.op S - c.op T := by ext1 x; simp
@[simp] theorem op_neg (T : E →L[ℂ] E) : c.op (-T) = -c.op T := by ext1 x; simp
@[simp] theorem op_zero : c.op 0 = 0 := by ext1 x; simp
@[simp] theorem op_one : c.op 1 = 1 := by ext1 x; simp [c.invol]
@[simp] theorem op_smul (r : ℂ) (T : E →L[ℂ] E) : c.op (r • T) = conj r • c.op T := by
  ext1 x; simp

theorem op_sum {α : Type*} (s : Finset α) (T : α → E →L[ℂ] E) :
    c.op (∑ i ∈ s, T i) = ∑ i ∈ s, c.op (T i) := by ext1 x; simp

theorem norm_op (T : E →L[ℂ] E) : ‖c.op T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem continuous_op : Continuous c.op :=
  (AddMonoidHomClass.isometry_of_norm
    (AddMonoidHom.mk' c.op c.op_add) fun T => le_antisymm (c.norm_op T)
      (by simpa using c.norm_op (c.op T))).continuous

theorem inner_map (x y : E) : ⟪c.toFun x, c.toFun y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hI : c.toFun ((RCLike.I : ℂ) • y) = -((RCLike.I : ℂ) • c.toFun y) := by
    rw [map_smulₛₗ]; simp
  have e1 : ‖c.toFun x + c.toFun y‖ = ‖x + y‖ := by rw [← map_add, c.norm_map]
  have e2 : ‖c.toFun x - c.toFun y‖ = ‖x - y‖ := by rw [← map_sub, c.norm_map]
  have e3 : ‖c.toFun x - (RCLike.I : ℂ) • c.toFun y‖ = ‖x + (RCLike.I : ℂ) • y‖ := by
    rw [← c.norm_map (x + _), map_add, hI, sub_eq_add_neg]
  have e4 : ‖c.toFun x + (RCLike.I : ℂ) • c.toFun y‖ = ‖x - (RCLike.I : ℂ) • y‖ := by
    rw [← c.norm_map (x - _), map_sub, hI, sub_neg_eq_add]
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ), inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y,
    e1, e2, e3, e4]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat]
  simp
  ring

theorem inner_map_left (x y : E) : ⟪c.toFun x, y⟫_ℂ = conj ⟪x, c.toFun y⟫_ℂ := by
  rw [← c.inner_map, c.invol]

@[simp] theorem op_star (T : E →L[ℂ] E) : c.op (star T) = star (c.op T) :=
  (star_eq_of_inner fun x y => by
    rw [op_apply, op_apply, c.inner_map_left, inner_star_left, ← c.inner_map, c.invol]).symm

/-- The componentwise conjugation on a Hilbert sum. -/
def pi (κ : Type) : AntiInv (HSum κ E) where
  toFun := LinearMap.mkContinuous
    { toFun := fun x => ⟨fun a => c.toFun (x a), memℓp_two (C := ‖x‖ ^ 2) fun s => by
        simp only [c.norm_map]; exact sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_sq x)⟩
      map_add' := fun x y => hsum_ext fun a => map_add c.toFun (x a) (y a)
      map_smul' := fun r x => hsum_ext fun a => map_smulₛₗ c.toFun r (x a) } 1 fun x => by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_sq_le_of_sum fun s => by
      change ∑ a ∈ s, ‖c.toFun (x a)‖ ^ 2 ≤ _
      simp only [c.norm_map]; exact sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_sq x))
  invol x := hsum_ext fun a => c.invol (x a)
  norm_map x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <|
    (hasSum_sq _).unique (by
      change HasSum (fun a => ‖c.toFun (x a)‖ ^ 2) _
      simpa only [c.norm_map] using hasSum_sq x)

@[simp] theorem pi_apply {κ : Type} (x : HSum κ E) (a : κ) : (c.pi κ).toFun x a = c.toFun (x a) :=
  rfl

theorem pi_incl {κ : Type} (a : κ) (x : E) : (c.pi κ).toFun (incl a x) = incl a (c.toFun x) :=
  hsum_ext fun b => by
    by_cases h : b = a
    · subst h; simp
    · simp [incl_apply_ne h]

theorem pi_op_slot {κ : Type} (i j : κ) (T : E →L[ℂ] E) :
    (c.pi κ).op (slot i j T) = slot i j (c.op T) := by
  ext1 x; simp [slot_apply, pi_incl]

end AntiInv

/-! ### Eigenspaces of a complex structure -/

section Eig

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The projection onto the `+i` eigenspace of the complex structure `J` on `p`. -/
def plusEig (p J : E →L[ℂ] E) : E →L[ℂ] E := (1 / 2 : ℂ) • (p - Complex.I • J)

/-- The projection onto the `-i` eigenspace of the complex structure `J` on `p`. -/
def minusEig (p J : E →L[ℂ] E) : E →L[ℂ] E := (1 / 2 : ℂ) • (p + Complex.I • J)

theorem minusEig_eq (p J : E →L[ℂ] E) : minusEig p J = plusEig p (-J) := by
  simp [minusEig, plusEig]

theorem plusEig_add_minusEig (p J : E →L[ℂ] E) : plusEig p J + minusEig p J = p := by
  rw [plusEig, minusEig]; module

theorem AntiInv.op_plusEig (c : AntiInv E) {p J : E →L[ℂ] E} (hp : c.op p = p)
    (hJ : c.op J = J) : c.op (plusEig p J) = minusEig p J := by
  simp [plusEig, minusEig, hp, hJ, map_ofNat]

theorem AntiInv.op_minusEig (c : AntiInv E) {p J : E →L[ℂ] E} (hp : c.op p = p)
    (hJ : c.op J = J) : c.op (minusEig p J) = plusEig p J := by
  rw [← c.op_plusEig hp hJ, c.op_op]

end Eig

namespace Frame

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Φ : Frame n μ ι E}
  [TopologicalSpace X] [AddAction (Lattice n) X]

variable (Φ) in
/-- An orthogonal complex structure on the subspace `p`. -/
structure CStr (p J : E →L[ℂ] E) : Prop where
  mor : Φ.Mor p p J
  sq : J * J = -p
  adj : star J = -J

variable {p q J : E →L[ℂ] E}

theorem CStr.neg (h : Φ.CStr p J) : Φ.CStr p (-J) :=
  ⟨⟨h.mor.src, h.mor.tgt, neg_mem h.mor.mem, by rw [neg_mul, h.mor.right],
    by rw [mul_neg, h.mor.left]⟩, by rw [neg_mul_neg, h.sq], by rw [star_neg, h.adj]⟩

theorem plusEig_eq (p J : E →L[ℂ] E) : plusEig p J = (1 / 2 : ℂ) • (p + (-Complex.I) • J) := by
  rw [plusEig, neg_smul, sub_eq_add_neg]

theorem CStr.inv_sq (h : Φ.CStr p J) : ((-Complex.I) • J) * ((-Complex.I) • J) = p := by
  rw [smul_mul_smul_comm, h.sq]; simp

theorem half_mul_half {H : E →L[ℂ] E} (m : Φ.Mor p p H) (hH : H * H = p) :
    (1 / 2 : ℂ) • (p + H) * (1 / 2 : ℂ) • (p + H) = (1 / 2 : ℂ) • (p + H) := by
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, m.src.idem, m.left, m.right, hH]
  module

theorem CStr.plus_mor (h : Φ.CStr p J) : Φ.Mor p p (plusEig p J) := by
  rw [plusEig_eq]; exact (h.mor.src.id.add (h.mor.smul _)).smul _

theorem CStr.plus (h : Φ.CStr p J) : Φ.Sub (plusEig p J) := by
  refine ⟨⟨?_, ?_⟩, h.plus_mor.mem⟩
  · change _ * _ = _
    rw [plusEig_eq]; exact half_mul_half (h.mor.smul _) h.inv_sq
  · change star _ = _
    have : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [plusEig, star_smul, this, star_sub, star_smul, h.mor.src.adj, h.adj]
    simp

theorem CStr.minus (h : Φ.CStr p J) : Φ.Sub (minusEig p J) := by
  rw [minusEig_eq]; exact h.neg.plus

theorem CStr.minus_mor (h : Φ.CStr p J) : Φ.Mor p p (minusEig p J) := by
  rw [minusEig_eq]; exact h.neg.plus_mor

theorem CStr.orth (h : Φ.CStr p J) : plusEig p J * minusEig p J = 0 := by
  have : minusEig p J = p - plusEig p J := eq_sub_of_add_eq' (plusEig_add_minusEig p J)
  rw [this, mul_sub, h.plus_mor.right, h.plus.idem, sub_self]

theorem CStr.mul_plus (h : Φ.CStr p J) : J * plusEig p J = Complex.I • plusEig p J := by
  rw [plusEig, mul_smul_comm, mul_sub, mul_smul_comm, h.mor.right, h.sq]
  match_scalars <;> ring_nf; simp; norm_num

theorem CStr.plus_mul (h : Φ.CStr p J) : plusEig p J * J = Complex.I • plusEig p J := by
  rw [plusEig, smul_mul_assoc, sub_mul, smul_mul_assoc, h.mor.left, h.sq]
  match_scalars <;> ring_nf; simp; norm_num

theorem CStr.mul_minus (h : Φ.CStr p J) : J * minusEig p J = (-Complex.I) • minusEig p J := by
  have := h.neg.mul_plus
  rw [← minusEig_eq, neg_mul, neg_eq_iff_eq_neg] at this
  rw [this, neg_smul]

theorem CStr.minus_mul (h : Φ.CStr p J) : minusEig p J * J = (-Complex.I) • minusEig p J := by
  have := h.neg.plus_mul
  rw [← minusEig_eq, mul_neg, neg_eq_iff_eq_neg] at this
  rw [this, neg_smul]

variable [IsFiniteMeasure μ] [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ]
  [ContinuousVAdd (Lattice n) X]

variable (Φ) in
/-- A conjugation of `E` compatible with the frame. -/
structure Conj extends AntiInv E where
  loc : ∀ T ∈ Φ.Loc, toAntiInv.op T ∈ Φ.Loc
  mult : ∀ T ∈ Φ.Mult, toAntiInv.op T ∈ Φ.Mult
  hs : ∀ T, Φ.L2 T → Φ.HS (toAntiInv.op T)
  trace : ∀ T ∈ Φ.TC, Φ.tr (toAntiInv.op T) = Φ.tr T

/-- A conjugation preserving `Loc` and fixing the trace vectors. -/
def Conj.of_ev (c : AntiInv E) (loc : ∀ T ∈ Φ.Loc, c.op T ∈ Φ.Loc)
    (hev : ∀ b, c.toFun (Φ.ev b) = Φ.ev b) : Φ.Conj where
  toAntiInv := c
  loc := loc
  mult T hT K hK := by
    have := hT _ (loc K hK)
    constructor
    · simpa using loc _ this.1
    · simpa using loc _ this.2
  hs T hT := by
    change Summable _
    simpa [hev, c.norm_map] using hT.2
  trace T _ := tsum_congr fun b => by
    rw [AntiInv.op_apply, hev]
    conv_lhs => rw [← hev b, c.inner_map]
    rw [hev, Complex.conj_re]

theorem Conj.tc (c : Φ.Conj) {A : E →L[ℂ] E} (hA : A ∈ Φ.TC) : c.op A ∈ Φ.TC :=
  tc_induction (P := fun A => c.op A ∈ Φ.TC) hA
    (fun S T hS hT => by
      rw [c.op_mul]; exact L2.tc_mul ⟨c.loc S hS.1, c.hs S hS⟩ ⟨c.loc T hT.1, c.hs T hT⟩)
    (by rw [c.op_zero]; exact zero_mem _)
    (fun _ _ _ _ h h' => by rw [c.op_add]; exact add_mem h h')
    fun r _ _ h => by rw [c.op_smul]; exact Submodule.smul_mem _ _ h

theorem Conj.mor (c : Φ.Conj) {D : E →L[ℂ] E} (h : Φ.Mor p q D) :
    Φ.Mor (c.op p) (c.op q) (c.op D) :=
  have s : ∀ r, Φ.Sub r → Φ.Sub (c.op r) := fun r hr =>
    ⟨⟨by change _ * _ = _; rw [← c.op_mul, hr.idem],
      by change star _ = _; rw [← c.op_star, hr.adj]⟩, c.mult r hr.mem⟩
  ⟨s p h.src, s q h.tgt, c.mult D h.mem, by rw [← c.op_mul, h.right],
    by rw [← c.op_mul, h.left]⟩

/-- Conjugation preserves the index. -/
theorem Conj.ind_op (c : Φ.Conj) {D : E →L[ℂ] E} (h : Φ.Fredholm p q D) :
    Φ.Fredholm (c.op p) (c.op q) (c.op D) ∧ Φ.ind (c.op p) (c.op q) (c.op D) = Φ.ind p q D := by
  obtain ⟨Q, G⟩ := h.exists_good
  have G' : Φ.GoodPar (c.op p) (c.op q) (c.op D) (c.op Q) :=
    ⟨c.mor G.fwd, c.mor G.bwd, by simpa using c.tc G.src, by simpa using c.tc G.tgt⟩
  refine ⟨G'.fredholm, ?_⟩
  rw [G'.ind_eq, G.ind_eq, ← c.trace _ G.src, ← c.trace _ G.tgt]
  simp

/-! ### Splitting along a decomposition -/

/-- The compression of `D` to summands `a ≤ p`, `b ≤ q` is Fredholm when the off-diagonal
blocks are trace class. -/
theorem GoodPar.compress {a b D Q : E →L[ℂ] E} (G : Φ.GoodPar p q D Q) (ha : Φ.Sub a)
    (hb : Φ.Sub b) (ap : a * p = a) (bq : b * q = b)
    (t0 : (q - b) * D * a ∈ Φ.TC) (t1 : b * D * (p - a) ∈ Φ.TC) :
    Φ.GoodPar a b (b * D * a) (a * Q * b) := by
  refine ⟨.mk' ha hb G.fwd.mem, .mk' hb ha G.bwd.mem, ?_, ?_⟩
  · have e : a - a * Q * b * (b * D * a) = a * (p - Q * D) * a + a * Q * ((q - b) * D * a) := by
      have : a * Q * b * (b * D * a) = a * Q * b * D * a := by
        simp only [mul_assoc, hb.idem']
      rw [this, mul_sub a, sub_mul, ap, ha.idem]
      simp only [mul_sub, sub_mul, mul_assoc, G.bwd.right']
      abel
    rw [e]
    exact add_mem (TC.rmul (TC.lmul ha.mem G.src) ha.mem) (TC.lmul (mul_mem ha.mem G.bwd.mem) t0)
  · have e : b - b * D * a * (a * Q * b) = b * (q - D * Q) * b + b * D * (p - a) * (Q * b) := by
      have : b * D * a * (a * Q * b) = b * D * a * Q * b := by
        simp only [mul_assoc, ha.idem']
      rw [this, mul_sub b, sub_mul, bq, hb.idem]
      simp only [mul_sub, sub_mul, mul_assoc, G.fwd.right']
      abel
    rw [e]
    exact add_mem (TC.rmul (TC.lmul hb.mem G.tgt) hb.mem) (TC.rmul t1 (mul_mem G.bwd.mem hb.mem))

/-- Off-diagonal blocks between eigenspaces for opposite eigenvalues are trace class. -/
theorem offdiag_tc {a b D J₀ J₁ : E →L[ℂ] E} {z : ℂ} (hz : z ≠ 0) (ma : a ∈ Φ.Mult)
    (mb : b ∈ Φ.Mult) (hb : b * J₁ = (-z) • b) (ha : J₀ * a = z • a)
    (t : J₁ * D - D * J₀ ∈ Φ.TC) : b * D * a ∈ Φ.TC := by
  have e : b * (J₁ * D - D * J₀) * a = (-(z + z)) • (b * D * a) := by
    rw [mul_sub, sub_mul, ← mul_assoc b, hb, smul_mul_assoc, smul_mul_assoc, ← mul_assoc b D, mul_assoc (b * D),
      ha, mul_smul_comm]
    module
  have t' := Submodule.smul_mem _ (-(z + z))⁻¹ (TC.rmul (TC.lmul mb t) ma)
  have hz2 : -(z + z) ≠ 0 := by rw [← two_mul]; simpa using hz
  rwa [e, smul_smul, inv_mul_cancel₀ hz2, one_smul] at t'

/-- **Halving.** If `D` intertwines the complex structures `J₀`, `J₁` up to a trace class
error and the conjugation `c` commutes with all data, the restriction of `D` to the `+i`
eigenspaces is Fredholm with half the index. -/
theorem Fredholm.halving {D J₀ J₁ : E →L[ℂ] E} (h : Φ.Fredholm p q D) (h₀ : Φ.CStr p J₀)
    (h₁ : Φ.CStr q J₁) (hJ : J₁ * D - D * J₀ ∈ Φ.TC) (c : Φ.Conj) (cD : c.op D = D)
    (c₀ : c.op J₀ = J₀) (c₁ : c.op J₁ = J₁) (cp : c.op p = p) (cq : c.op q = q) :
    Φ.Fredholm (plusEig p J₀) (plusEig q J₁) (plusEig q J₁ * D * plusEig p J₀) ∧
      Φ.ind (plusEig p J₀) (plusEig q J₁) (plusEig q J₁ * D * plusEig p J₀) =
        Φ.ind p q D / 2 := by
  obtain ⟨Q, G⟩ := h.exists_good
  have t0 := offdiag_tc Complex.I_ne_zero h₀.plus.mem h₁.minus.mem h₁.minus_mul h₀.mul_plus hJ
  have t1 := offdiag_tc (neg_ne_zero.2 Complex.I_ne_zero) h₀.minus.mem h₁.plus.mem
    (by rw [neg_neg, h₁.plus_mul]) h₀.mul_minus hJ
  have ep : p - plusEig p J₀ = minusEig p J₀ := sub_eq_of_eq_add' (plusEig_add_minusEig p J₀).symm
  have eq : q - plusEig q J₁ = minusEig q J₁ := sub_eq_of_eq_add' (plusEig_add_minusEig q J₁).symm
  have G' := G.compress h₀.plus h₁.plus h₀.plus_mor.right h₁.plus_mor.right (eq ▸ t0) (ep ▸ t1)
  refine ⟨G'.fredholm, ?_⟩
  obtain ⟨f2, i2⟩ := c.ind_op G'.fredholm
  rw [c.op_mul, c.op_mul, cD, c.op_plusEig cp c₀, c.op_plusEig cq c₁] at f2 i2
  have fs := G'.fredholm.osum f2 h₀.orth h₁.orth
  have is := G'.fredholm.ind_osum f2 h₀.orth h₁.orth
  rw [plusEig_add_minusEig, plusEig_add_minusEig] at fs is
  have split : D - (plusEig q J₁ * D * plusEig p J₀ + minusEig q J₁ * D * minusEig p J₀) =
      minusEig q J₁ * D * plusEig p J₀ + plusEig q J₁ * D * minusEig p J₀ := by
    rw [sub_eq_iff_eq_add]
    conv_lhs => rw [← G.fwd.right, ← G.fwd.left, ← plusEig_add_minusEig p J₀,
      ← plusEig_add_minusEig q J₁]
    simp only [add_mul, mul_add]; abel
  have := (fs.of_sub_mem G.fwd (split ▸ add_mem t0 t1)).2
  rw [this, is, i2]; ring

/-- Halving when `D` intertwines the complex structures exactly. -/
theorem Fredholm.halving_of_eq {D J₀ J₁ : E →L[ℂ] E} (h : Φ.Fredholm p q D)
    (h₀ : Φ.CStr p J₀) (h₁ : Φ.CStr q J₁) (hJ : J₁ * D = D * J₀) (c : Φ.Conj)
    (cD : c.op D = D) (c₀ : c.op J₀ = J₀) (c₁ : c.op J₁ = J₁) (cp : c.op p = p)
    (cq : c.op q = q) :
    Φ.Fredholm (plusEig p J₀) (plusEig q J₁) (plusEig q J₁ * D * plusEig p J₀) ∧
      Φ.ind (plusEig p J₀) (plusEig q J₁) (plusEig q J₁ * D * plusEig p J₀) =
        Φ.ind p q D / 2 :=
  h.halving h₀ h₁ (by rw [hJ, sub_self]; exact zero_mem _) c cD c₀ c₁ cp cq

end Frame

/-! ### The standard conjugation -/

section Std

variable {α : Type} [MeasurableSpace α] {ν : Measure α}

theorem coeFn_starLp (ξ : Lp ℂ 2 ν) : ((star ξ : Lp ℂ 2 ν) : α → ℂ) =ᵐ[ν] fun a => conj (ξ a) :=
  Lp.coeFn_star ξ

theorem norm_starLp (ξ : Lp ℂ 2 ν) : ‖(star ξ : Lp ℂ 2 ν)‖ = ‖ξ‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (f := ((star ξ : Lp ℂ 2 ν) : α → ℂ))
    (g := (ξ : α → ℂ)) (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)]
  filter_upwards [coeFn_starLp ξ] with a ha
  rw [ha, Complex.norm_conj]

/-- Pointwise complex conjugation on `L²`. -/
def lpConj : AntiInv (Lp ℂ 2 ν) where
  toFun := LinearMap.mkContinuous
    { toFun := star
      map_add' := fun ξ η => Lp.ext (by
        filter_upwards [coeFn_starLp (ξ + η), Lp.coeFn_add (star ξ) (star η), coeFn_starLp ξ,
          coeFn_starLp η, Lp.coeFn_add ξ η] with a h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add])
      map_smul' := fun r ξ => Lp.ext (by
        filter_upwards [coeFn_starLp (r • ξ), Lp.coeFn_smul (conj r) (star ξ), coeFn_starLp ξ,
          Lp.coeFn_smul r ξ] with a h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]) }
    1 fun ξ => by rw [one_mul]; exact (norm_starLp ξ).le
  invol := star_star
  norm_map := norm_starLp

theorem coeFn_lpConj (ξ : Lp ℂ 2 ν) :
    ((lpConj.toFun ξ : Lp ℂ 2 ν) : α → ℂ) =ᵐ[ν] fun a => conj (ξ a) := coeFn_starLp ξ

end Std

variable {n : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} {ι : Type}

theorem lpConj_traceVec [IsFiniteMeasure μ] : lpConj.toFun (traceVec n μ) = traceVec n μ := by
  refine traceVec_unique ?_ isTraceVector_traceVec
  filter_upwards [coeFn_lpConj (traceVec n μ), isTraceVector_traceVec (n := n) (μ := μ)]
    with q h1 h2
  rw [h1, h2]; by_cases h : q.2 = 0 <;> simp [h]

variable [TopologicalSpace X] [AddAction (Lattice n) X] [IsFiniteMeasure μ]
  [OpensMeasurableSpace X] [CompactSpace X] [Invariant n μ] [ContinuousVAdd (Lattice n) X]

theorem lpConj_op_mono (h : Lattice n) (f : C(X, ℂ)) :
    lpConj.op (mono μ h f) = mono μ h (star f) := by
  ext1 ξ; apply Lp.ext
  filter_upwards [coeFn_lpConj (mono μ h f (lpConj.toFun ξ)), coeFn_mono h f (lpConj.toFun ξ),
    ae_back h (coeFn_lpConj ξ), coeFn_mono h (star f) ξ] with q h1 h2 h3 h4
  rw [AntiInv.op_apply, h1, h2, h3, h4]
  simp

/-- Conjugation preserves the crossed product. -/
theorem lpConj_op_mem {T : Op n μ} (hT : T ∈ crossedProduct n μ) :
    lpConj.op T ∈ crossedProduct n μ := by
  refine crossedProduct_induction (P := fun T => lpConj.op T ∈ crossedProduct n μ)
    (isClosed_crossedProduct.preimage lpConj.continuous_op) (fun T hT => ?_) hT
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨h, f, rfl⟩ := hT
    rw [lpConj_op_mono]; exact mono_mem _ _
  | zero => rw [AntiInv.op_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [AntiInv.op_add]; exact add_mem h1 h2
  | smul r _ _ h1 => rw [AntiInv.op_smul]; exact SMulMemClass.smul_mem _ h1

namespace Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Φ : Frame n μ ι E}

/-- The conjugation of any frame that acts as complex conjugation in every copy. -/
def Conj.of_V (c : AntiInv E) (hV : ∀ a x, c.toFun (Φ.V a x) = Φ.V a (lpConj.toFun x)) :
    Φ.Conj :=
  Conj.of_ev (Φ := Φ) c (fun T hT => by
    have hC : ∀ a y, Φ.C a (c.toFun y) = lpConj.toFun (Φ.C a y) := fun a y =>
      ext_inner_left ℂ fun x => by
        rw [C, adjoint_inner_right, ← lpConj.invol x, ← hV, c.inner_map, lpConj.inner_map,
          adjoint_inner_right]
    have hs : ∀ a b B, c.op (Φ.single a b B) = Φ.single a b (lpConj.op B) := fun a b B => by
      ext1 y; simp only [AntiInv.op_apply, single_apply, hV, hC]
    refine loc_induction (P := fun T => c.op T ∈ Φ.Loc)
      (isClosed_loc.preimage c.continuous_op) (fun F T h => ?_) hT
    rw [← h.1, ← h.2.1, ← mul_assoc, cut_mul_mul_cut, c.op_sum]
    refine sum_mem_loc _ fun a _ => ?_
    rw [c.op_sum]
    exact sum_mem_loc _ fun b _ => by rw [hs]; exact single_mem_loc a b (lpConj_op_mem (h.2.2 a b)))
    fun b => by rw [ev, hV, lpConj_traceVec]

end Frame

variable (n μ ι) in
/-- The standard conjugation on the standard frame. -/
def stdConj : (stdFrame n μ ι).Conj := Frame.Conj.of_V (lpConj.pi ι) fun a x => lpConj.pi_incl a x

@[simp] theorem stdConj_apply (x : StdH n μ ι) (a : ι) :
    (stdConj n μ ι).toFun x a = lpConj.toFun (x a) := rfl

theorem stdConj_blk (T : StdH n μ ι →L[ℂ] StdH n μ ι) (a b : ι) :
    (stdFrame n μ ι).blk a b ((stdConj n μ ι).op T) = lpConj.op ((stdFrame n μ ι).blk a b T) := by
  ext1 x
  simp only [Frame.blk_apply, stdFrame_C, stdFrame_V, AntiInv.op_apply,
    evl_apply, stdConj_apply]
  exact congrArg (fun y => lpConj.toFun (T y a)) (lpConj.pi_incl b x)

end

end GapLabelling.Oper
end
