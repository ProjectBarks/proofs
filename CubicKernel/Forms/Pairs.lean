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
public import CubicKernel.Interface
public import CubicKernel.Forms.Alg

@[expose] public section

/-!
# Square classes of units as pairs of ternary forms

For a member `(P, Q)` and a norm-one unit `s` of its field, the pair
`(gram s, gram (t s))` with `t = 1 + N u` consists of integral symmetric matrices of
determinant one with `det (x A - B) = f(x)`. A common zero of the two forms, or of their
adjugates, forces `s` or `s / t` to be a square. Every member has a unit for which neither
happens, and for a bad member this unit is a square at every root of `g` modulo `v ∈ Qv`.
-/

set_option linter.all false

namespace CubicKernel.Forms

open Matrix NumberField Module CubicKernel.Core

/-! ## The family in coordinates -/

/-- The cubic `g` of the family. -/
def famG {R : Type*} [CommRing R] (N P Q : R) : Cub R := ⟨N * P, P + N * Q, Q⟩

/-- The element `t = 1 + N u`. -/
def famT {R : Type*} [CommRing R] (N : R) : Vec3 R := ![1, N, 0]

/-- The cubic `f` of the family. -/
def famF {R : Type*} [CommRing R] (N P Q : R) : Cub R :=
  ⟨-3 + N ^ 2 * P, 3 - N ^ 2 * P + N ^ 3 * Q, -1⟩

section Fam

variable {R S : Type*} [CommRing R] [CommRing S] (N P Q : R)

theorem nrm_famT : (famG N P Q).nrm (famT N) = 1 := by simp [famG, famT, Cub.nrm]; ring

theorem nrm_sub_famT (x : R) :
    (famG N P Q).nrm (x • Cub.one - famT N) = (famF N P Q).ev x := by
  simp [famG, famT, famF, Cub.nrm, Cub.one, Cub.ev]; ring

theorem det_pencil_fam {s : Vec3 R} (hs : (famG N P Q).nrm s = 1) (x : R) :
    (x • (famG N P Q).gram s - (famG N P Q).gram ((famG N P Q).mul (famT N) s)).det =
      (famF N P Q).ev x := by
  rw [Cub.det_pencil, nrm_sub_famT, hs, mul_one]

theorem famT_eq : famT N = Cub.one + N • Cub.gen := by
  ext i; fin_cases i <;> simp [famT, Cub.one, Cub.gen]

theorem gram_famT (s : Vec3 R) :
    (famG N P Q).gram ((famG N P Q).mul (famT N) s) =
      (famG N P Q).gram s + N • (famG N P Q).gram ((famG N P Q).mul Cub.gen s) := by
  rw [famT_eq, Cub.mul_add_left, Cub.one_mul, Cub.mul_smul_left, Cub.gram_add, Cub.gram_smul]

theorem famG_map (φ : R →+* S) : (famG N P Q).map φ = famG (φ N) (φ P) (φ Q) := by
  simp [famG, Cub.map]

theorem famT_map (φ : R →+* S) : vmap φ (famT N) = famT (φ N) := by
  ext i; fin_cases i <;> simp [famT]

end Fam

theorem famF_int (N : ℕ) (P Q : ℤ) : famF (N : ℤ) P Q = ⟨fB N P, fC N P Q, -1⟩ := rfl

theorem famG_int (N : ℕ) (P Q : ℤ) : famG (N : ℤ) P Q = ⟨gA N P Q, gB N P Q, Q⟩ := rfl

theorem qf_add {R : Type*} [CommRing R] (A B : Mat3 R) (v : Vec3 R) :
    qf (A + B) v = qf A v + qf B v := by simp [qf, add_mulVec]

theorem qf_smul {R : Type*} [CommRing R] (k : R) (A : Mat3 R) (v : Vec3 R) :
    qf (k • A) v = k * qf A v := by simp [qf, smul_mulVec]

/-! ## Common zeros over a field -/

namespace Cub

variable {K : Type*} [Field K] (g : Cub K)

/-- `x` is a square in the algebra. -/
def Sq (x : Vec3 K) : Prop := ∃ w, g.mul w w = x

/-- The algebra has no zero divisors. -/
def Dom : Prop := ∀ x, g.nrm x = 0 → x = 0

variable {g}

theorem Sq.mul {x y : Vec3 K} (hx : g.Sq x) (hy : g.Sq y) : g.Sq (g.mul x y) := by
  obtain ⟨w, rfl⟩ := hx; obtain ⟨w', rfl⟩ := hy
  refine ⟨g.mul w w', ?_⟩
  rw [mul_assoc, g.mul_left_comm w', ← mul_assoc]

theorem Sq.adj {x : Vec3 K} (hx : g.Sq x) : g.Sq (g.adj x) := by
  obtain ⟨w, rfl⟩ := hx; exact ⟨g.adj w, (g.adj_mul w w).symm⟩

theorem adj_adj {x : Vec3 K} (hx : g.nrm x = 1) : g.adj (g.adj x) = x := by
  have h1 := g.adj_mul_self hx
  have h2 := g.adj_mul_self (x := g.adj x) (by rw [nrm_adj, hx, one_pow])
  calc g.adj (g.adj x) = g.mul (g.mul x (g.adj x)) (g.adj (g.adj x)) := by rw [h1, one_mul]
    _ = x := by rw [mul_assoc, h2, mul_one]

theorem Sq.of_adj {x : Vec3 K} (hx : g.nrm x = 1) (h : g.Sq (g.adj x)) : g.Sq x :=
  adj_adj hx ▸ h.adj

theorem sq_of_mul_sq (hd : g.Dom) {s v : Vec3 K} (hs : g.nrm s = 1) (hv : v ≠ 0)
    (h2 : g.mul s (g.mul v v) 2 = 0) (h1 : g.mul gen (g.mul s (g.mul v v)) 2 = 0) : g.Sq s := by
  have hk := g.eq_scalar h2 h1
  generalize g.mul s (g.mul v v) 0 = k at hk
  have hn : g.nrm v ≠ 0 := fun h => hv (hd v h)
  have hk3 : k ^ 3 = g.nrm v ^ 2 := by
    have := congrArg g.nrm hk
    rw [nrm_scalar, nrm_mul, nrm_mul, hs, _root_.one_mul] at this
    rw [← this]; ring
  refine ⟨(k ^ 2 / g.nrm v ^ 2) • g.adj v, ?_⟩
  rw [mul_smul_left, mul_smul_right, smul_smul]
  have : k ^ 2 / g.nrm v ^ 2 * (k ^ 2 / g.nrm v ^ 2) = k / g.nrm v ^ 2 := by
    field_simp; linear_combination k * hk3
  rw [this]
  have e : g.mul (g.mul s (g.mul v v)) (g.mul (g.adj v) (g.adj v)) = (g.nrm v ^ 2) • s := by
    rw [← adj_mul, mul_assoc, mul_adj', nrm_mul, mul_smul_right, mul_one, sq]
  rw [hk, mul_smul_left, one_mul] at e
  rw [div_eq_inv_mul, mul_smul, e, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_smul]

/-- A common zero of `gram s` and `gram (u s)` makes `s` a square. -/
theorem sq_of_common_zero (hd : g.Dom) {s v : Vec3 K} (hs : g.nrm s = 1) (hv : v ≠ 0)
    (hA : qf (g.gram s) v = 0) (hB : qf (g.gram (g.mul gen s)) v = 0) : g.Sq s := by
  rw [qf_gram, neg_eq_zero] at hA hB
  rw [mul_assoc] at hB
  exact sq_of_mul_sq hd hs hv hA hB

theorem lamI_mulVec_ne_zero {v : Vec3 K} (hv : v ≠ 0) : g.lamI *ᵥ v ≠ 0 := fun h => hv (by
  rw [← one_mulVec v, ← g.lamM_mul_lamI, ← mulVec_mulVec, h, mulVec_zero])

end Cub

section Exc

variable {K : Type*} [Field K] {N P Q : K}

/-- `s` is exceptional: `s` or `s / t` is a square. -/
def Exc (N P Q : K) (s : Vec3 K) : Prop :=
  (famG N P Q).Sq s ∨ (famG N P Q).Sq ((famG N P Q).mul s ((famG N P Q).adj (famT N)))

/-- A common zero of the two forms makes `s` exceptional. -/
theorem exc_of_common_zero (hd : (famG N P Q).Dom) (hN : N ≠ 0) {s v : Vec3 K}
    (hs : (famG N P Q).nrm s = 1) (hv : v ≠ 0) (hA : qf ((famG N P Q).gram s) v = 0)
    (hB : qf ((famG N P Q).gram ((famG N P Q).mul (famT N) s)) v = 0) : Exc N P Q s := by
  rw [gram_famT, qf_add, qf_smul, hA, zero_add] at hB
  exact Or.inl (Cub.sq_of_common_zero hd hs hv hA ((mul_eq_zero.1 hB).resolve_left hN))

/-- A common zero of the two dual forms makes `s` exceptional. -/
theorem exc_of_common_dual_zero (hd : (famG N P Q).Dom) (hN : N ≠ 0) {s v : Vec3 K}
    (hs : (famG N P Q).nrm s = 1) (hv : v ≠ 0)
    (hA : qf ((famG N P Q).gram s).adjugate v = 0)
    (hB : qf ((famG N P Q).gram ((famG N P Q).mul (famT N) s)).adjugate v = 0) :
    Exc N P Q s := by
  have ht := nrm_famT N P Q
  rw [Cub.qf_adjugate_gram] at hA hB
  set g := famG N P Q
  set t := famT N
  have hts : g.nrm (g.mul t s) = 1 := by rw [Cub.nrm_mul, ht, hs, mul_one]
  have hts' : g.nrm (g.adj (g.mul t s)) = 1 := by rw [Cub.nrm_adj, hts, one_pow]
  have e : g.adj s = g.mul t (g.adj (g.mul t s)) := by
    rw [Cub.adj_mul, ← Cub.mul_assoc, g.adj_mul_self ht, Cub.one_mul]
  rw [e, gram_famT, qf_add, qf_smul, hB, zero_add] at hA
  have hsq := (Cub.sq_of_common_zero hd hts' (Cub.lamI_mulVec_ne_zero hv) hB
    ((mul_eq_zero.1 hA).resolve_left hN)).of_adj hts
  right
  have := hsq.mul (⟨g.adj t, rfl⟩ : g.Sq (g.mul (g.adj t) (g.adj t)))
  convert this using 1
  rw [g.mul_comm t s, Cub.mul_assoc, ← g.mul_assoc t, g.adj_mul_self ht, Cub.one_mul]

end Exc

/-! ## Monogenic cubic fields -/

/-- Cast from `ℤ`. -/
abbrev zc (R : Type*) [CommRing R] : ℤ →+* R := Int.castRingHom R

/-- A monogenic cubic field. -/
structure Mono (L : Type) [Field L] [NumberField L] where
  g : Cub ℤ
  u : 𝓞 L
  rank : finrank ℚ L = 3
  root : (g.map (zc (𝓞 L))).ev u = 0
  span : ∀ y : 𝓞 L, ∃ i j k : ℤ, y = i + j * u + k * u ^ 2

noncomputable section

namespace Mono

variable {L : Type} [Field L] [NumberField L] (F : Mono L)

/-- The integral basis `1, u, u²`. -/
def bas : Basis (Fin 3) ℤ (𝓞 L) :=
  basisOfTopLeSpanOfCardEqFinrank ![1, F.u, F.u ^ 2] (fun y _ => by
    obtain ⟨i, j, k, rfl⟩ := F.span y
    have hm : ∀ i, (![1, F.u, F.u ^ 2] : Fin 3 → 𝓞 L) i ∈
        Submodule.span ℤ (Set.range (![1, F.u, F.u ^ 2] : Fin 3 → 𝓞 L)) := fun i =>
      Submodule.subset_span ⟨i, rfl⟩
    simpa using add_mem (add_mem (zsmul_mem (hm 0) i) (zsmul_mem (hm 1) j))
      (zsmul_mem (hm 2) k)) (by rw [RingOfIntegers.rank, F.rank]; rfl)

/-- The rational basis `1, u, u²`. -/
def basQ : Basis (Fin 3) ℚ L := F.bas.localizationLocalization ℚ (nonZeroDivisors ℤ) L

theorem bas_apply (i : Fin 3) : F.bas i = (![1, F.u, F.u ^ 2] : Fin 3 → 𝓞 L) i := by
  rw [bas, coe_basisOfTopLeSpanOfCardEqFinrank]

theorem basQ_apply (i : Fin 3) : F.basQ i = (F.bas i : L) := by
  simp only [basQ, Basis.localizationLocalization_apply]

/-- The cubic over `ℚ`. -/
abbrev gQ : Cub ℚ := F.g.map (zc ℚ)

/-- The integer with given coordinates. -/
def ev (x : Vec3 ℤ) : 𝓞 L := Cub.val F.u (vmap (zc (𝓞 L)) x)

/-- Coordinates of an integer. -/
def co (y : 𝓞 L) : Vec3 ℤ := F.bas.repr y

/-- The element of `L` with given coordinates. -/
def evQ (x : Vec3 ℚ) : L := Cub.val (F.u : L) (vmap (Rat.castHom L) x)

/-- Coordinates of an element of `L`. -/
def coQ (y : L) : Vec3 ℚ := F.basQ.repr y

theorem rootQ : (F.gQ.map (Rat.castHom L)).ev (F.u : L) = 0 := by
  have := congrArg (algebraMap (𝓞 L) L) F.root
  simpa [Cub.ev] using this

theorem ev_eq (x : Vec3 ℤ) : F.ev x = ∑ i, x i • F.bas i := by
  simp [ev, Cub.val, Fin.sum_univ_three, bas_apply]

theorem evQ_eq (x : Vec3 ℚ) : F.evQ x = ∑ i, x i • F.basQ i := by
  simp [evQ, Cub.val, Fin.sum_univ_three, basQ_apply, bas_apply, Rat.smul_def]

@[simp] theorem ev_co (y : 𝓞 L) : F.ev (F.co y) = y := by rw [ev_eq]; exact F.bas.sum_repr y

@[simp] theorem evQ_coQ (y : L) : F.evQ (F.coQ y) = y := by
  rw [evQ_eq]; exact F.basQ.sum_repr y

@[simp] theorem co_ev (x : Vec3 ℤ) : F.co (F.ev x) = x := by
  rw [ev_eq, co, F.bas.repr_sum_self]

@[simp] theorem coQ_evQ (x : Vec3 ℚ) : F.coQ (F.evQ x) = x := by
  rw [evQ_eq, coQ, F.basQ.repr_sum_self]

theorem ev_inj : Function.Injective F.ev := Function.LeftInverse.injective F.co_ev
theorem evQ_inj : Function.Injective F.evQ := Function.LeftInverse.injective F.coQ_evQ

theorem ev_mul (x y : Vec3 ℤ) : F.ev (F.g.mul x y) = F.ev x * F.ev y := by
  rw [ev, ← Cub.mul_map, Cub.val_mul _ F.root]; rfl

theorem evQ_mul (x y : Vec3 ℚ) : F.evQ (F.gQ.mul x y) = F.evQ x * F.evQ y := by
  rw [evQ, ← Cub.mul_map, Cub.val_mul _ F.rootQ]; rfl

theorem co_mul (x y : 𝓞 L) : F.co (x * y) = F.g.mul (F.co x) (F.co y) :=
  F.ev_inj (by rw [ev_mul, ev_co, ev_co, ev_co])

theorem coe_ev (x : Vec3 ℤ) : (F.ev x : L) = F.evQ (vmap (zc ℚ) x) := by
  simp [ev, evQ, Cub.val]

theorem ev_one : F.ev Cub.one = 1 := by rw [ev, Cub.one_map, Cub.val_one]

theorem norm_evQ (x : Vec3 ℚ) : Algebra.norm ℚ (F.evQ x) = F.gQ.nrm x := by
  rw [Algebra.norm_eq_matrix_det F.basQ, ← Cub.det_mulM]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have : F.basQ j = F.evQ (Pi.single j 1) := by rw [evQ_eq]; simp
  rw [this, ← evQ_mul]
  change F.coQ _ i = _
  rw [coQ_evQ, Cub.mul, mulVec_single_one]; rfl

theorem norm_ev (x : Vec3 ℤ) : Algebra.norm ℚ (F.ev x : L) = F.g.nrm x := by
  rw [coe_ev, norm_evQ, Cub.nrm_map]; rfl

theorem dom : F.gQ.Dom := fun x hx => F.evQ_inj (by
  rw [← norm_evQ, Algebra.norm_eq_zero_iff] at hx
  rw [hx]; simp [evQ, Cub.val])

theorem sq_iff (x : Vec3 ℚ) : F.gQ.Sq x ↔ IsSquare (F.evQ x) := by
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨F.evQ w, evQ_mul _ _ _⟩
  · rintro ⟨w, hw⟩; exact ⟨F.coQ w, F.evQ_inj (by rw [evQ_mul, evQ_coQ, hw])⟩

/-- The unit with given coordinates of norm one. -/
def unit (x : Vec3 ℤ) (hx : F.g.nrm x = 1) : (𝓞 L)ˣ :=
  ⟨F.ev x, F.ev (F.g.adj x), by rw [← ev_mul, F.g.adj_mul_self hx, ev_one],
    by rw [← ev_mul, F.g.mul_comm, F.g.adj_mul_self hx, ev_one]⟩

/-- The reduction map at a root of `g` modulo `v`. -/
def red {v : ℕ} (r : ZMod v) (hr : (F.g.map (zc (ZMod v))).ev r = 0) : 𝓞 L →+* ZMod v where
  toFun y := Cub.val r (vmap (zc (ZMod v)) (F.co y))
  map_one' := by rw [← F.ev_one, co_ev, Cub.one_map, Cub.val_one]
  map_mul' x y := by rw [co_mul, ← Cub.mul_map, Cub.val_mul _ hr]
  map_zero' := by
    have : F.co 0 = 0 := by ext; simp [co]
    simp [this, Cub.val]
  map_add' x y := by
    have : F.co (x + y) = F.co x + F.co y := by ext; simp [co]
    simp [this, Cub.val]; ring

theorem red_ev {v : ℕ} (r : ZMod v) (hr : (F.g.map (zc (ZMod v))).ev r = 0) (x : Vec3 ℤ) :
    F.red r hr (F.ev x) = Cub.val r (vmap (zc (ZMod v)) x) := by
  change Cub.val r (vmap _ (F.co (F.ev x))) = _
  rw [co_ev]

end Mono

/-! ## A nonexceptional unit -/

section Units

variable {L : Type} [Field L] [NumberField L]

/-- Exponents of a unit in the fundamental system. -/
def uexp (x : (𝓞 L)ˣ) : Fin (NumberField.Units.rank L) → ℤ :=
  (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose.2

/-- Exponent of the `i`-th fundamental unit. -/
def uco (i : Fin (NumberField.Units.rank L)) (x : (𝓞 L)ˣ) : ℤ := uexp x i

theorem uexp_eq {x ζ : (𝓞 L)ˣ} {f : Fin (NumberField.Units.rank L) → ℤ}
    (hζ : ζ ∈ NumberField.Units.torsion L)
    (h : x = ζ * ∏ i, NumberField.Units.fundSystem L i ^ f i) : uexp x = f :=
  congrArg Prod.snd ((NumberField.Units.exist_unique_eq_mul_prod L x).unique
    (y₂ := (⟨ζ, hζ⟩, f)) (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose_spec h)

theorem exists_uexp (x : (𝓞 L)ˣ) : ∃ ζ ∈ NumberField.Units.torsion L,
    x = ζ * ∏ i, NumberField.Units.fundSystem L i ^ uexp x i :=
  ⟨_, (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose.1.2,
    (NumberField.Units.exist_unique_eq_mul_prod L x).exists.choose_spec⟩

theorem uco_mul (i : Fin (NumberField.Units.rank L)) (x y : (𝓞 L)ˣ) :
    uco i (x * y) = uco i x + uco i y := by
  obtain ⟨ζ, hζ, hx⟩ := exists_uexp x
  obtain ⟨η, hη, hy⟩ := exists_uexp y
  have : uexp (x * y) = uexp x + uexp y := uexp_eq (mul_mem hζ hη) (by
    simp only [Pi.add_apply, _root_.zpow_add, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, ← hx, ← hy])
  simp [uco, this]

theorem uco_neg (i : Fin (NumberField.Units.rank L)) (x : (𝓞 L)ˣ) : uco i (-x) = uco i x := by
  have : (-1 : (𝓞 L)ˣ) ∈ NumberField.Units.torsion L := (CommGroup.mem_torsion _).2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩)
  have h : uco i (-1 : (𝓞 L)ˣ) = 0 := by
    rw [uco, uexp_eq (f := 0) this (by simp)]; rfl
  rw [← neg_one_mul, uco_mul, h, zero_add]

theorem uco_fund (i j : Fin (NumberField.Units.rank L)) :
    uco i (NumberField.Units.fundSystem L j) = if j = i then 1 else 0 := by
  rw [uco, uexp_eq (f := Pi.single j 1) (one_mem _) (by simp [Pi.single_apply])]
  simp [Pi.single_apply, eq_comm]

theorem even_uco {x : (𝓞 L)ˣ} (hx : IsSquare (x : L)) (i : Fin (NumberField.Units.rank L)) :
    Even (uco i x) := by
  obtain ⟨w, hw⟩ := hx
  have hint : IsIntegral ℤ w := IsIntegral.of_pow (n := 2) two_pos (by
    rw [sq, ← hw]; exact RingOfIntegers.isIntegral_coe _)
  let w' : 𝓞 L := ⟨w, hint⟩
  have hw' : (x : 𝓞 L) = w' * w' := RingOfIntegers.ext hw
  obtain ⟨y, hy⟩ : IsUnit w' := isUnit_of_mul_isUnit_left (hw' ▸ x.isUnit)
  have : x = y * y := Units.ext (by rw [Units.val_mul, hy, hw'])
  rw [this, uco_mul]; exact ⟨_, rfl⟩

theorem exists_norm_one (hL : finrank ℚ L = 3) (x : (𝓞 L)ˣ) :
    ∃ y : (𝓞 L)ˣ, Algebra.norm ℚ (y : L) = 1 ∧ ∀ i, uco i y = uco i x := by
  rcases (abs_eq zero_le_one).1 (NumberField.Units.norm L x) with h | h
  · exact ⟨x, h, fun _ => rfl⟩
  · refine ⟨-x, ?_, fun i => uco_neg i x⟩
    have : ((-x : (𝓞 L)ˣ) : L) = algebraMap ℚ L (-1) * x := by simp
    rw [this, map_mul, Algebra.norm_algebraMap, hL, h]; norm_num

/-- In a totally real cubic field some norm-one unit `s` has neither `s` nor `s t⁻¹` a
square. -/
theorem exists_unit_not_sq (hL : finrank ℚ L = 3) [IsTotallyReal L] (t : (𝓞 L)ˣ) :
    ∃ s : (𝓞 L)ˣ, Algebra.norm ℚ (s : L) = 1 ∧ ¬ IsSquare (s : L) ∧
      ¬ IsSquare ((s * t⁻¹ : (𝓞 L)ˣ) : L) := by
  have hr : NumberField.Units.rank L = 2 := by
    have h1 := InfinitePlace.card_add_two_mul_card_eq_rank L
    have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces L
    have h3 := IsTotallyReal.nrComplexPlaces_eq_zero L
    rw [NumberField.Units.rank]; omega
  let i : Fin (NumberField.Units.rank L) := ⟨0, by omega⟩
  let j : Fin (NumberField.Units.rank L) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨a, ha, ha'⟩ := exists_norm_one hL (NumberField.Units.fundSystem L i)
  obtain ⟨b, hb, hb'⟩ := exists_norm_one hL (NumberField.Units.fundSystem L j)
  have ai : uco i a = 1 := by simp [ha', uco_fund]
  have aj : uco j a = 0 := by simp [ha', uco_fund, hij]
  have bi : uco i b = 0 := by simp [hb', uco_fund, hij.symm]
  have bj : uco j b = 1 := by simp [hb', uco_fund]
  by_contra hcon
  push Not at hcon
  have key : ∀ s : (𝓞 L)ˣ, Algebra.norm ℚ (s : L) = 1 →
      (Even (uco i s) ∧ Even (uco j s)) ∨
        (Even (uco i s + uco i t⁻¹) ∧ Even (uco j s + uco j t⁻¹)) := fun s hs => by
    by_cases h : IsSquare (s : L)
    · exact Or.inl ⟨even_uco h i, even_uco h j⟩
    · have h' := hcon s hs h
      exact Or.inr ⟨uco_mul i s t⁻¹ ▸ even_uco h' i, uco_mul j s t⁻¹ ▸ even_uco h' j⟩
  have k1 := key a ha
  have k2 := key b hb
  have k3 := key (a * b) (by rw [NumberField.Units.coe_mul, map_mul, ha, hb, mul_one])
  simp only [uco_mul, ai, aj, bi, bj, Int.even_iff] at k1 k2 k3
  omega

end Units

/-! ## Encoding a bad member -/

/-- The data attached to a bad member. -/
structure Enc (R : Req) (N : ℕ) (P Q : ℤ) where
  s : Vec3 ℤ
  nrm : (famG (N : ℤ) P Q).nrm s = 1
  dom : (famG (N : ℚ) P Q).Dom
  nonexc : ¬ Exc (N : ℚ) P Q (vmap (zc ℚ) s)
  loc : ∀ v ∈ R.Qv, ∀ r : ZMod v, (famG (N : ZMod v) P Q).ev r = 0 →
    IsSquare (Cub.val r (vmap (zc (ZMod v)) s))

theorem famG_cast {S : Type*} [CommRing S] (N : ℕ) (P Q : ℤ) :
    (famG (N : ℤ) P Q).map (zc S) = famG (N : S) P Q := by
  rw [famG_map]; simp

theorem famT_cast {S : Type*} [CommRing S] (N : ℕ) : vmap (zc S) (famT (N : ℤ)) = famT (N : S) := by
  rw [famT_map]; simp

/-- Every bad member carries a nonexceptional norm-one unit that is a square at every root
modulo every `v ∈ Qv`. -/
theorem nonempty_enc {R : Req} {N : ℕ} {X : ℝ} {P Q : ℤ} (hM : Member R N X P Q)
    (hD : ¬ Detected R N P Q) : Nonempty (Enc R N P Q) := by
  unfold Detected at hD
  push Not at hD
  obtain ⟨L, _, _, u, hF, hW⟩ := hD
  obtain ⟨hreal, -, hspan⟩ := hM.props L u hF
  let F : Mono L := ⟨famG (N : ℤ) P Q, u, hF.1, hF.2, hspan⟩
  let t := F.unit (famT (N : ℤ)) (nrm_famT _ _ _)
  obtain ⟨s, hs, h1, h2⟩ := exists_unit_not_sq hF.1 t
  have hQ : F.gQ = famG (N : ℚ) P Q := famG_cast N P Q
  refine ⟨⟨F.co s, ?_, hQ ▸ F.dom, ?_, ?_⟩⟩
  · have : ((F.g.nrm (F.co s) : ℤ) : ℚ) = 1 := by rw [← F.norm_ev, F.ev_co]; exact hs
    exact_mod_cast this
  · unfold Exc; rw [← famT_cast, ← hQ]
    rintro (h | h)
    · rw [F.sq_iff, ← F.coe_ev, F.ev_co] at h; exact h1 h
    · rw [Cub.adj_map, Cub.mul_map, F.sq_iff, ← F.coe_ev, F.ev_mul, F.ev_co] at h
      exact h2 h
  · intro v hv r hr
    rw [← famG_cast] at hr
    by_contra hsq
    refine hW s ⟨hs, v, hv, F.red r hr, ?_⟩
    rw [← F.ev_co (s : 𝓞 L), F.red_ev]; exact hsq

namespace Enc

variable {R : Req} {N : ℕ} {P Q : ℤ} (E : Enc R N P Q)

/-- The first form. -/
def A : Mat3 ℤ := (famG (N : ℤ) P Q).gram E.s

/-- The form `(B - A)/N`. -/
def C : Mat3 ℤ := (famG (N : ℤ) P Q).gram ((famG (N : ℤ) P Q).mul Cub.gen E.s)

/-- The second form. -/
def B : Mat3 ℤ := (famG (N : ℤ) P Q).gram ((famG (N : ℤ) P Q).mul (famT (N : ℤ)) E.s)

theorem B_eq : E.B = E.A + (N : ℤ) • E.C := gram_famT _ _ _ _

theorem det_A : E.A.det = 1 := by rw [A, Cub.det_gram, E.nrm]

theorem det_B : E.B.det = 1 := by rw [B, Cub.det_gram, Cub.nrm_mul, nrm_famT, E.nrm, mul_one]

theorem A_symm : E.Aᵀ = E.A := Cub.gram_transpose _ _

theorem B_symm : E.Bᵀ = E.B := Cub.gram_transpose _ _

theorem pencil (x : ℤ) : (x • E.A - E.B).det = (⟨fB N P, fC N P Q, -1⟩ : Cub ℤ).ev x :=
  det_pencil_fam _ _ _ E.nrm x

theorem vmap_ne_zero {v : Vec3 ℤ} (hv : v ≠ 0) : vmap (zc ℚ) v ≠ 0 := fun h =>
  hv (funext fun i => by simpa using congrFun h i)

theorem no_common_zero (hN : N ≠ 0) {v : Vec3 ℤ} (hv : v ≠ 0) (hA : qf E.A v = 0)
    (hB : qf E.B v = 0) : False := by
  refine E.nonexc (exc_of_common_zero E.dom (Nat.cast_ne_zero.2 hN) ?_ (vmap_ne_zero hv) ?_ ?_)
  · rw [← famG_cast, Cub.nrm_map, E.nrm, map_one]
  · rw [← famG_cast, Cub.gram_map, qf_mmap]; exact (congrArg _ hA).trans (map_zero _)
  · rw [← famG_cast, ← famT_cast, Cub.mul_map, Cub.gram_map, qf_mmap]
    exact (congrArg _ hB).trans (map_zero _)

theorem no_common_dual_zero (hN : N ≠ 0) {v : Vec3 ℤ} (hv : v ≠ 0)
    (hA : qf E.A.adjugate v = 0) (hB : qf E.B.adjugate v = 0) : False := by
  refine E.nonexc (exc_of_common_dual_zero E.dom (Nat.cast_ne_zero.2 hN) ?_
    (vmap_ne_zero hv) ?_ ?_)
  · rw [← famG_cast, Cub.nrm_map, E.nrm, map_one]
  · rw [← famG_cast, Cub.gram_map, adjugate_mmap, qf_mmap]
    exact (congrArg _ hA).trans (map_zero _)
  · rw [← famG_cast, ← famT_cast, Cub.mul_map, Cub.gram_map, adjugate_mmap, qf_mmap]
    exact (congrArg _ hB).trans (map_zero _)

end Enc

end

end CubicKernel.Forms
