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

public import SuperApproximation.BoundedAffine.Levi
public import SuperApproximation.BoundedAffine.Certificates

/-!
# Layers of vectors and cocycles at large primes

`Vv M p L j g x` says that `g ∈ kH (p^L)` and `v g ≡ p^j x` modulo `p^(j+1)`. Cocycles
modulo `p` vanishing on `kH (p^L)` are coboundaries, so every vector is attained on
`kH (p^L)`.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset SuperApproximation Shared Matrix
open scoped commutatorElement

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

/-! ### Digits of vectors -/

section Digit
variable {q₀ D p j : ℕ}

/-- `v ≡ p^j x` modulo `p^(j+1)`. -/
def VLay (p j : ℕ) (v : SVec q₀ D) (x : RVec p D) : Prop :=
  ∃ y : SVec q₀ D, rv p y = x ∧ Dv (p ^ j * p) (v - p ^ j • y)

/-- The `j`-th digit of `v`. -/
def vdig (p j : ℕ) (v : SVec q₀ D) : RVec p D := Classical.epsilon (VLay p j v)

namespace VLay
variable (hp : p ∈ moduli q₀) {v w : SVec q₀ D} {x y : RVec p D}
include hp

theorem zero : VLay p j (0 : SVec q₀ D) 0 := ⟨0, rv_zero hp.2, by simpa using Dv.zero⟩

theorem dv (h : VLay p j v x) : Dv (p ^ j) v :=
  let ⟨y, _, h⟩ := h; by simpa using (h.of_dvd (dvd_mul_right _ _)).add (Dv.smul _ y)

theorem add (h : VLay p j v x) (h' : VLay p j w y) : VLay p j (v + w) (x + y) := by
  obtain ⟨a, rfl, h⟩ := h; obtain ⟨b, rfl, h'⟩ := h'
  exact ⟨_, rv_add hp.2 _ _, by rw [smul_add, add_sub_add_comm]; exact h.add h'⟩

theorem neg (h : VLay p j v x) : VLay p j (-v) (-x) := by
  obtain ⟨a, rfl, h⟩ := h
  exact ⟨_, rv_neg hp.2 _, by rw [smul_neg, neg_sub_neg, ← neg_sub]; exact h.neg⟩

theorem sub (h : VLay p j v x) (h' : VLay p j w y) : VLay p j (v - w) (x - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add hp (h'.neg hp)

theorem congr (h : VLay p j v x) (e : Dv (p ^ j * p) (w - v)) : VLay p j w x :=
  let ⟨a, ha, h⟩ := h; ⟨a, ha, by simpa using e.add h⟩

theorem mulVec (h : VLay p j v x) (A : SMat q₀ D) :
    VLay p j (A *ᵥ v) (smod hp.2 A *ᵥ x) := by
  obtain ⟨a, rfl, h⟩ := h
  exact ⟨_, rv_mulVec hp.2 _ _, by rw [← mulVec_smul, ← mulVec_sub]; exact h.mulVec_left A⟩

theorem of_dv (h : Dv (p ^ (j + 1)) v) : VLay p j v 0 :=
  (zero hp).congr hp (by rwa [sub_zero, ← pow_succ])

theorem eq_zero_iff (h : VLay p j v x) : Dv (p ^ (j + 1)) v ↔ x = 0 := by
  obtain ⟨a, rfl, h⟩ := h
  rw [pow_succ, ← dv_iff_rv hp]
  constructor
  · intro hv
    exact dv_of_nsmul_v (pow_pos hp.1 j) (by simpa using hv.sub h)
  · intro ha
    simpa using h.add (ha.smul_smul (p ^ j))

theorem unique (h : VLay p j v x) (h' : VLay p j v y) : x = y :=
  sub_eq_zero.1 (((h.sub hp h').eq_zero_iff hp).1 (by rw [sub_self]; exact Dv.zero))

theorem exists_of_dv (h : Dv (p ^ j) v) : ∃ x, VLay p j v x :=
  let ⟨a, e⟩ := h; ⟨_, a, rfl, by rw [e, sub_self]; exact Dv.zero⟩

theorem dig (h : Dv (p ^ j) v) : VLay p j v (vdig p j v) :=
  Classical.epsilon_spec (exists_of_dv hp h)

theorem zero_iff : VLay p 0 v x ↔ rv p v = x := by
  constructor
  · rintro ⟨a, rfl, h⟩
    exact (rv_eq_iff_dv hp _ _).2 (by simpa using h)
  · rintro rfl; exact ⟨v, rfl, by simpa using Dv.zero⟩

end VLay
end Digit

/-! ### Good primes -/

section Model
variable {q₀ d : ℕ} {Ω : Finset (GL (Fin d) ℚ)} (M : AffModel q₀ d Ω)

/-- `g` is a pure vector modulo `p^L` with `j`-th digit `x`. -/
def Vv (p L j : ℕ) (g : gen Ω) (x : RVec p M.n) : Prop :=
  g ∈ M.kH (p ^ L) ∧ VLay p j (sV M g) x

/-- The `j`-th digit of the vector of `g`. -/
def vd (p j : ℕ) (g : gen Ω) : RVec p M.n := vdig p j (sV M g)

/-- An invariant subgroup of `V` modulo `p`. -/
def VInv (p : ℕ) (W : AddSubgroup (RVec p M.n)) : Prop := ∀ g, ∀ x ∈ W, va M p g x ∈ W

/-- A cocycle with values in `V / W` modulo `p`. -/
def VCoc (p : ℕ) (W : AddSubgroup (RVec p M.n)) (z : gen Ω → RVec p M.n) : Prop :=
  ∀ g h, z (g * h) - (z g + va M p g (z h)) ∈ W

/-- A large prime at which all the structure statements hold. -/
structure AGood (p : ℕ) : Prop where
  good : Good M.toModel p
  big : ¬ p ∣ M.c
  link : FLink M p
  shift : ∃ (n : ℕ) (h : Fin n → gen Ω), ∀ x : RVec p M.𝔤.D,
    ∃ y : Fin n → RVec p M.𝔤.D, ∑ k, (ract M.toModel p (h k) (y k) - y k) = x
  brk : ∃ (n : ℕ) (a : Fin n → RVec p M.𝔤.D), ∀ x : RVec p M.𝔤.D,
    ∃ y : Fin n → RVec p M.𝔤.D, ∑ k, brk M.toModel (a k) (y k) = x
  vshift : ∃ (n : ℕ) (h : Fin n → gen Ω), ∀ x : RVec p M.n,
    ∃ y : Fin n → RVec p M.n, ∑ k, (va M p (h k) (y k) - y k) = x
  vf : ∀ x : RVec p M.n, ∃ y : Fin M.𝔤.D → RVec p M.n,
    ∑ k, vf M (cv (Pi.single k 1 : ZVec M.𝔤.D)) (y k) = x
  dense : ∀ (W : AddSubgroup (RVec p M.n)) (w : RVec p M.n),
    (∀ g, vv M p g - (va M p g w - w) ∈ W) → W = ⊤
  coc : ∀ N : Submodule (ZMod p) (RVec p M.n),
    (∀ g, ∀ w ∈ N, (red p (M.σ g)).mulVec w ∈ N) →
    ∀ z : gen Ω → RVec p M.n, (∀ g ∈ M.kH p, z g ∈ N) →
      (∀ g h, z (g * h) - (z g + (red p (M.σ g)).mulVec (z h)) ∈ N) →
      ∃ w, ∀ g, z g - (red p (M.σ g) - 1).mulVec w ∈ N

theorem exists_agood (hLa : LayersC) (hCo : CocycleC) :
    ∃ p₀ : ℕ, ∀ p, p.Prime → ¬ p ∣ q₀ → p₀ < p → AGood M p := by
  obtain ⟨p₁, h₁⟩ := exists_goodPrime M.toModel hLa
  obtain ⟨p₂, h₂⟩ := exists_link M
  obtain ⟨n₃, p₃, h, h₃⟩ := exists_shift M.toModel
  obtain ⟨n₄, p₄, a, h₄⟩ := exists_brk M.toModel
  obtain ⟨n₅, p₅, h', h₅⟩ := exists_vshift M
  obtain ⟨p₆, h₆⟩ := exists_vf M
  obtain ⟨p₇, h₇⟩ := exists_vdense M
  obtain ⟨p₈, h₈⟩ := hCo q₀ d Ω M
  refine ⟨M.c + p₁ + p₂ + p₃ + p₄ + p₅ + p₆ + p₇ + p₈, fun p hp hq hlt =>
    ⟨h₁ p hp hq (by omega), not_dvd_c M (by omega), h₂ p hp hq (by omega),
      ⟨_, h, h₃ p hp hq (by omega)⟩, ⟨_, _, h₄ p hp (by omega)⟩, ⟨_, h', h₅ p hp hq (by omega)⟩,
      h₆ p hp hq (by omega), h₇ p hp hq (by omega), h₈ p hp hq (by omega)⟩⟩

variable {M} {p : ℕ}

namespace AGood
variable (G : AGood M p)
include G

theorem mod : p ∈ moduli q₀ := G.good.mod
theorem pmod (j : ℕ) : p ^ j ∈ moduli q₀ := G.good.pmod j

theorem anti {i j : ℕ} (h : i ≤ j) : M.kH (p ^ j) ≤ M.kH (p ^ i) :=
  kH_anti M (G.pmod j) (pow_dvd_pow p h)

theorem le_one {j : ℕ} (h : 1 ≤ j) : M.kH (p ^ j) ≤ M.kH p :=
  kH_anti M (G.pmod j) (dvd_pow_of_pos h)

theorem mem_one {g : gen Ω} : g ∈ M.kH (p ^ 1) ↔ g ∈ M.kH p := by rw [pow_one]

theorem comm_mem {j : ℕ} {g : gen Ω} (hg : g ∈ M.ker (p ^ j)) (h : gen Ω) :
    ⁅h, g⁆ ∈ M.kH (p ^ j) := by
  rw [← commutatorElement_inv]
  exact inv_mem (M.central p j G.good.prime G.good.ndvd G.big g hg h)

theorem agree {j : ℕ} (hj : 1 ≤ j) {g : gen Ω} (h : g ∈ M.kH (p ^ j))
    (h' : g ∈ M.ker (p ^ (j + 1))) : g ∈ M.kH (p ^ (j + 1)) :=
  M.agree p j G.good.prime G.good.ndvd G.big hj ⟨h, h'⟩

theorem ker_le {j : ℕ} {g : gen Ω} (h : g ∈ M.kH (p ^ j)) : g ∈ M.ker (p ^ j) :=
  kH_le M (G.pmod j) h

theorem lv {j : ℕ} (hj : 1 ≤ j) {g : gen Ω} (h : g ∈ M.kH (p ^ j)) :
    Lv M.toModel p j g (lvec M.toModel p j g) := G.good.lv hj (G.ker_le h)

theorem mem_succ {j : ℕ} (hj : 1 ≤ j) {g g' : gen Ω} {x : RVec p M.𝔤.D}
    (hg : g ∈ M.kH (p ^ j)) (hg' : g' ∈ M.kH (p ^ j)) (h : Lv M.toModel p j g x)
    (h' : Lv M.toModel p j g' x) : g⁻¹ * g' ∈ M.kH (p ^ (j + 1)) :=
  G.agree hj (mul_mem (inv_mem hg) hg') ((h.mem_iff G.good hj h').2 rfl)

/-- Every vector of the `j`-th layer is realized in `kH (p^j)` by commutators. -/
theorem exists_lv {j : ℕ} (hj : 1 ≤ j) (x : RVec p M.𝔤.D) :
    ∃ g ∈ M.kH (p ^ j), Lv M.toModel p j g x := by
  obtain ⟨n, h, hh⟩ := G.shift
  obtain ⟨y, rfl⟩ := hh x
  choose c hc using fun k => G.good.full j hj (y k)
  refine ⟨cprod h c, list_prod_mem fun _ hm => ?_,
    Lv.ofFn_prod G.good hj fun k => (hc k).shift G.good hj (h k)⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hm
  exact G.comm_mem ((hc k).mem G.good) _

/-- A subgroup containing `kH (p^(j+1))` and realizing every vector of the layer contains
`kH (p^j)`. -/
theorem le_of_lv {j : ℕ} (hj : 1 ≤ j) {H : Subgroup (gen Ω)} (hH : M.kH (p ^ (j + 1)) ≤ H)
    (h : ∀ x, ∃ g ∈ H, g ∈ M.kH (p ^ j) ∧ Lv M.toModel p j g x) : M.kH (p ^ j) ≤ H := by
  intro g hg
  obtain ⟨a, ha, ha', hl⟩ := h _
  simpa using mul_mem ha (hH (G.mem_succ hj ha' hg hl (G.lv hj hg)))

/-- The same for sums of vectors. -/
theorem exists_lv_sum {j n : ℕ} (hj : 1 ≤ j) {H : Subgroup (gen Ω)} {y : Fin n → RVec p M.𝔤.D}
    (h : ∀ k, ∃ g ∈ H, g ∈ M.kH (p ^ j) ∧ Lv M.toModel p j g (y k)) :
    ∃ g ∈ H, g ∈ M.kH (p ^ j) ∧ Lv M.toModel p j g (∑ k, y k) := by
  choose c hc hc' hl using h
  have : ∀ K : Subgroup (gen Ω), (∀ k, c k ∈ K) → (List.ofFn c).prod ∈ K := fun K hK =>
    list_prod_mem fun _ hm => let ⟨k, e⟩ := List.mem_ofFn.1 hm; e ▸ hK k
  exact ⟨_, this H hc, this _ hc', Lv.ofFn_prod G.good hj hl⟩

end AGood

/-! ### Pure vectors -/

namespace Vv
variable (G : AGood M p) {L j : ℕ} {g g' : gen Ω} {x y : RVec p M.n}
include G

theorem dvS (hj : j < L) (h : g ∈ M.kH (p ^ L)) : Dv (p ^ j * p) (sS M g - 1) :=
  pow_succ p j ▸ dv_sS M (G.pmod _) (G.anti hj h)

theorem one : Vv M p L j 1 0 := ⟨one_mem _, by rw [sV_one]; exact VLay.zero G.mod⟩

theorem mul (hj : j < L) (h : Vv M p L j g x) (h' : Vv M p L j g' y) :
    Vv M p L j (g * g') (x + y) := by
  refine ⟨mul_mem h.1 h'.1, ?_⟩
  rw [sV_mul]
  exact (h.2.add G.mod h'.2).congr G.mod (by
    rw [add_sub_add_left_eq_sub]; exact dv_mulVec_sub' (dvS G hj h.1) _)

theorem inv (hj : j < L) (h : Vv M p L j g x) : Vv M p L j g⁻¹ (-x) := by
  refine ⟨inv_mem h.1, ?_⟩
  rw [sV_inv]
  exact (h.2.neg G.mod).congr G.mod (by
    rw [neg_sub_neg, ← neg_sub]; exact (dv_mulVec_sub' (dvS G hj (inv_mem h.1)) _).neg)

theorem conj_mem (h : g ∈ M.kH (p ^ L)) (u : gen Ω) : u * g * u⁻¹ ∈ M.kH (p ^ L) :=
  (kH_normal M (G.pmod L)).conj_mem g h u

theorem conj (hj : j < L) (h : Vv M p L j g x) (u : gen Ω) :
    Vv M p L j (u * g * u⁻¹) (va M p u x) := by
  refine ⟨conj_mem G h.1 u, ?_⟩
  rw [sV_conj]
  exact (h.2.mulVec G.mod (sS M u)).congr G.mod (by
    rw [sub_sub_cancel_left]; exact ((dvS G hj (conj_mem G h.1 u)).mulVec_right _).neg)

theorem shift (hj : j < L) (h : Vv M p L j g x) (u : gen Ω) :
    Vv M p L j ⁅u, g⁆ (va M p u x - x) := by
  rw [sub_eq_add_neg, commutatorElement_def]
  exact (h.conj G hj u).mul G hj (h.inv G hj)

theorem shift' (hj : j < L) (h : Vv M p L j g x) (u : gen Ω) :
    Vv M p L j ⁅g, u⁆ (x - va M p u x) := by
  rw [← commutatorElement_inv, ← neg_sub]
  exact (h.shift G hj u).inv G hj

/-- The commutator of a Levi element of the `j`-th layer with a pure vector. -/
theorem deep (hj1 : 1 ≤ j) (hj : j < L) {a : RVec p M.𝔤.D} (hg : g ∈ M.kH (p ^ j))
    (hl : Lv M.toModel p j g a) (h : Vv M p L 0 g' y) : Vv M p L j ⁅g, g'⁆ (vf M a y) := by
  have hc : ⁅g, g'⁆ ∈ M.kH (p ^ L) := mul_mem (conj_mem G h.1 g) (inv_mem h.1)
  refine ⟨hc, ?_⟩
  obtain ⟨a, rfl, hl⟩ := hl
  obtain rfl := (VLay.zero_iff G.mod).1 h.2
  refine ⟨_, rv_fG G.mod.2 a (sV M g'), ?_⟩
  have h1 := (Dv.mulVec_right (G.link j hj1 g a hg hl) (sV M g'))
  have h2 := (dvS G hj hc).mulVec_right (sV M g')
  have h3 := (dvS G hj (conj_mem G h.1 g)).mulVec_right (sV M g)
  rw [sV_comm]
  convert (h1.sub h2).sub h3 using 1
  simp only [sub_mulVec, smul_mulVec, one_mulVec]
  abel

theorem ofFn_prod (hj : j < L) {n : ℕ} {f : Fin n → gen Ω} {v : Fin n → RVec p M.n}
    (h : ∀ i, Vv M p L j (f i) (v i)) : Vv M p L j (List.ofFn f).prod (∑ i, v i) := by
  induction n with
  | zero => simpa using one G
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact (h 0).mul G hj (ih fun i => h i.succ)

theorem of_mem (h : g ∈ M.kH (p ^ L)) (h' : Dv (p ^ (j + 1)) (sV M g)) : Vv M p L j g 0 :=
  ⟨h, VLay.of_dv G.mod h'⟩

theorem dig (h : g ∈ M.kH (p ^ L)) (h' : Dv (p ^ j) (sV M g)) : Vv M p L j g (vd M p j g) :=
  ⟨h, VLay.dig G.mod h'⟩

theorem zero_layer (h : g ∈ M.kH (p ^ L)) : Vv M p L 0 g (vv M p g) :=
  ⟨h, (VLay.zero_iff G.mod).2 rfl⟩

theorem dv_succ (h : Vv M p L j g x) : Dv (p ^ (j + 1)) (sV M g) ↔ x = 0 :=
  h.2.eq_zero_iff G.mod

end Vv

/-! ### Cocycles -/

namespace VCoc
variable (G : AGood M p) {W : AddSubgroup (RVec p M.n)} {z : gen Ω → RVec p M.n}
  (hz : VCoc M p W z)
include G hz

theorem one : z 1 ∈ W := by
  have := neg_mem (hz 1 1)
  rwa [mul_one, va_one G.mod, neg_sub, add_sub_cancel_left] at this

theorem mul_mem' {g h : gen Ω} (hg : g ∈ M.kH p) : z (g * h) - (z g + z h) ∈ W := by
  have := hz g h; rwa [va_of_mem G.mod hg] at this

theorem inv {g : gen Ω} (hg : g ∈ M.kH p) : z g⁻¹ + z g ∈ W := by
  have := sub_mem (one G hz) (mul_mem' G hz (h := g) (inv_mem hg))
  rwa [inv_mul_cancel, sub_sub_cancel] at this

theorem congr {g g' : gen Ω} (hg : g ∈ M.kH p) (e : z (g⁻¹ * g') ∈ W) : z g' - z g ∈ W := by
  have := add_mem (mul_mem' G hz (h := g⁻¹ * g') hg) e
  rw [mul_inv_cancel_left] at this
  convert this using 1; abel

theorem conj {g : gen Ω} (hg : g ∈ M.kH p) (u : gen Ω) :
    z (u * g * u⁻¹) - va M p u (z g) ∈ W := by
  have h1 := hz (u * g * u⁻¹) u
  have h2 := hz u g
  rw [inv_mul_cancel_right] at h1
  rw [va_of_mem G.mod ((kH_normal M G.mod).conj_mem g hg u)] at h1
  convert sub_mem h2 h1 using 1; abel

/-- The subgroup where the cocycle vanishes. -/
def ker (hW : VInv M p W) : Subgroup (gen Ω) where
  carrier := {g | z g ∈ W}
  mul_mem' {g h} hg hh := by
    simpa using add_mem (hz g h) (add_mem hg (hW g _ hh))
  one_mem' := one G hz
  inv_mem' {g} hg := by
    have := sub_mem (sub_mem (one G hz) (hz g⁻¹ g)) (hW g⁻¹ _ hg)
    rw [inv_mul_cancel] at this
    change z g⁻¹ ∈ W
    convert this using 1; abel

theorem sub_cob (w : RVec p M.n) : VCoc M p W fun g => z g - (va M p g w - w) := fun g h => by
  convert hz g h using 1
  simp only [va_mul G.mod, va_sub]; abel

theorem mono {W' : AddSubgroup (RVec p M.n)} (h : W ≤ W') : VCoc M p W' z :=
  fun g h' => h (hz g h')

end VCoc

theorem vcoc_vv (hp : p ∈ moduli q₀) (W : AddSubgroup (RVec p M.n)) : VCoc M p W (vv M p) :=
  fun g h => by rw [vv_mul hp, sub_self]; exact zero_mem _

namespace AGood
variable (G : AGood M p) {W : AddSubgroup (RVec p M.n)} {z : gen Ω → RVec p M.n}
include G

theorem coc' (hW : VInv M p W) (hz : VCoc M p W z) (h : ∀ g ∈ M.kH p, z g ∈ W) :
    ∃ w, ∀ g, z g - (va M p g w - w) ∈ W := by
  have := Fact.mk G.good.prime
  obtain ⟨w, hw⟩ := G.coc (AddSubgroup.toZModSubmodule p W) hW z h hz
  exact ⟨w, fun g => by have := hw g; rw [sub_mulVec, one_mulVec] at this; exact this⟩

/-- If the cocycle vanishes on `kH (p^(j+1))` and on generators of the layer, it vanishes
on `kH (p^j)`. -/
theorem coc_layer (hz : VCoc M p W z) {j n : ℕ} (hj : 1 ≤ j)
    (h : ∀ g ∈ M.kH (p ^ (j + 1)), z g ∈ W)
    (hc : ∀ x, ∃ y : Fin n → RVec p M.𝔤.D, ∑ k, y k = x ∧
      ∀ k, ∃ c ∈ M.kH (p ^ j), Lv M.toModel p j c (y k) ∧ z c ∈ W) :
    ∀ g ∈ M.kH (p ^ j), z g ∈ W := by
  let H : Subgroup (gen Ω) :=
    { carrier := {g | g ∈ M.kH (p ^ j) ∧ z g ∈ W}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        simpa using add_mem (hz.mul_mem' G (h := b) (G.le_one hj ha.1)) (add_mem ha.2 hb.2)⟩
      one_mem' := ⟨one_mem _, hz.one G⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        simpa using sub_mem (hz.inv G (G.le_one hj ha.1)) ha.2⟩ }
  have : M.kH (p ^ j) ≤ H := G.le_of_lv hj (fun g hg => ⟨G.anti j.le_succ hg, h g hg⟩)
    fun x => by
      obtain ⟨y, rfl, hc⟩ := hc x
      obtain ⟨g, hg, -, hl⟩ := G.exists_lv_sum hj (H := H) fun k =>
        let ⟨c, hc, hl, hzc⟩ := hc k; ⟨c, ⟨hc, hzc⟩, hc, hl⟩
      exact ⟨g, hg, hg.1, hl⟩
  exact fun g hg => (this hg).2

/-- Cocycles vanish on the layers `j ≥ 2`. -/
theorem coc_deep (hz : VCoc M p W z) (j : ℕ)
    (h : ∀ g ∈ M.kH (p ^ (j + 3)), z g ∈ W) : ∀ g ∈ M.kH (p ^ (j + 2)), z g ∈ W := by
  obtain ⟨n, a, ha⟩ := G.brk
  refine G.coc_layer (n := n) hz (by omega) h fun x => ?_
  obtain ⟨y, hy⟩ := ha x
  refine ⟨_, hy, fun k => ?_⟩
  obtain ⟨b, hb, hb'⟩ := G.exists_lv (j := j + 1) (by omega) (y k)
  obtain ⟨c, hc, hc'⟩ := G.exists_lv le_rfl (a k)
  have hb1 := G.le_one (by omega) hb
  have hc1 := G.mem_one.1 hc
  have hcb := (kH_normal M G.mod).conj_mem b hb1 c
  refine ⟨⁅c, b⁆, ?_, ?_, ?_⟩
  · have := kH_comm M (G.pmod 1) (G.pmod (j + 1)) hc hb
    rwa [← pow_add, add_comm] at this
  · have := hc'.comm G.good le_rfl (by omega) hb'
    rwa [add_comm] at this
  · have := add_mem (hz.mul_mem' G (h := b⁻¹) hcb) (hz.inv G hb1)
    have := add_mem this (hz.conj G hb1 c)
    rw [va_of_mem G.mod hc1] at this
    rw [commutatorElement_def]
    convert this using 1; abel

theorem coc_two (hz : VCoc M p W z) {L : ℕ} (h : ∀ g ∈ M.kH (p ^ L), z g ∈ W) :
    ∀ g ∈ M.kH (p ^ 2), z g ∈ W := by
  have : ∀ i j, L ≤ i + (j + 2) → ∀ g ∈ M.kH (p ^ (j + 2)), z g ∈ W := by
    intro i
    induction i with
    | zero => exact fun j hj g hg => h g (G.anti (by omega) hg)
    | succ i ih => exact fun j hj => G.coc_deep hz j (ih (j + 1) (by omega))
  exact this L 0 (by omega)

/-- Cocycles modulo `p` vanishing on `kH (p^L)` are coboundaries. -/
theorem coboundary (hW : VInv M p W) (hz : VCoc M p W z) {L : ℕ}
    (h : ∀ g ∈ M.kH (p ^ L), z g ∈ W) : ∃ w, ∀ g, z g - (va M p g w - w) ∈ W := by
  have h2 := G.coc_two hz h
  -- the image of `kH p`
  let I : AddSubgroup (RVec p M.n) :=
    { carrier := {x | ∃ g ∈ M.kH p, x - z g ∈ W}
      add_mem' := fun {x y} ⟨g, hg, hx⟩ ⟨g', hg', hy⟩ => ⟨g * g', mul_mem hg hg', by
        convert sub_mem (add_mem hx hy) (hz.mul_mem' G (h := g') hg) using 1; abel⟩
      zero_mem' := ⟨1, one_mem _, by simpa using neg_mem (hz.one G)⟩
      neg_mem' := fun {x} ⟨g, hg, hx⟩ => ⟨g⁻¹, inv_mem hg, by
        convert neg_mem (add_mem hx (hz.inv G hg)) using 1; abel⟩ }
  have hWI : W ≤ I := fun x hx => ⟨1, one_mem _, sub_mem hx (hz.one G)⟩
  have hI : VInv M p I := fun u x ⟨g, hg, hx⟩ =>
    ⟨_, (kH_normal M G.mod).conj_mem g hg u, by
      have := sub_mem (hW u _ hx) (hz.conj G hg u)
      rwa [va_sub, sub_sub_sub_cancel_right] at this⟩
  obtain ⟨w, hw⟩ := G.coc' hI (hz.mono G hWI) fun g hg => ⟨g, hg, by simp⟩
  refine ⟨w, ?_⟩
  have hz' := hz.sub_cob G w
  let H := hz'.ker G hW
  have hcov : KCovers (M.kH p) H := fun g => by
    obtain ⟨k, hk, e⟩ := hw g
    refine ⟨k⁻¹ * g, ?_, ?_⟩
    · change z (k⁻¹ * g) - (va M p (k⁻¹ * g) w - w) ∈ W
      rw [va_mul G.mod, va_of_mem G.mod (inv_mem hk)]
      have := add_mem (add_mem (hz.mul_mem' G (h := g) (inv_mem hk)) (hz.inv G hk)) e
      convert this using 1; abel
    · rw [show (k⁻¹ * g)⁻¹ * g = g⁻¹ * k * g⁻¹⁻¹ by group]
      exact (kH_normal M G.mod).conj_mem k hk _
  have hcov2 := G.good.nosplit H fun g =>
    let ⟨a, ha, e⟩ := hcov g; ⟨a, ha, kH_le M G.mod e⟩
  obtain ⟨n, u, hu⟩ := G.shift
  choose u' hu' eu using fun k => hcov (u k)
  have h1 : ∀ g ∈ M.kH (p ^ 1), z g - (va M p g w - w) ∈ W := by
    refine G.coc_layer (n := n) hz' le_rfl (fun g hg => ?_) fun x => ?_
    · rw [va_of_mem G.mod (G.le_one one_le_two hg), sub_self, sub_zero]; exact h2 g hg
    obtain ⟨y, hy⟩ := hu x
    refine ⟨_, hy, fun k => ?_⟩
    obtain ⟨b, hb⟩ := G.good.full 1 le_rfl (y k)
    obtain ⟨b', hb', eb⟩ := hcov2 b
    have hl : Lv M.toModel p 1 b' (y k) :=
      hb.congr G.good le_rfl (inv_mul_symm eb)
    refine ⟨⁅u' k, b'⁆, G.comm_mem (hl.mem G.good) _, ?_, ?_⟩
    · rw [← G.good.ract_congr (kH_le M G.mod (eu k))]
      exact hl.shift G.good le_rfl _
    · exact (show ⁅u' k, b'⁆ ∈ H from mul_mem (mul_mem (mul_mem (hu' k) hb')
        (inv_mem (hu' k))) (inv_mem hb'))
  intro g
  obtain ⟨a, ha, e⟩ := hcov g
  have : g ∈ H := by simpa using mul_mem ha (show a⁻¹ * g ∈ H from h1 _ (G.mem_one.2 e))
  exact this

/-- Every vector modulo `p` is attained on `kH (p^(L+1))`. -/
theorem full_zero (L : ℕ) (x : RVec p M.n) : ∃ g, Vv M p (L + 1) 0 g x := by
  have hL := Nat.succ_pos L
  let I : AddSubgroup (RVec p M.n) :=
    { carrier := {x | ∃ g, Vv M p (L + 1) 0 g x}
      add_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨_, hg.mul G hL hg'⟩
      zero_mem' := ⟨1, Vv.one G⟩
      neg_mem' := fun ⟨g, hg⟩ => ⟨_, hg.inv G hL⟩ }
  obtain ⟨w, hw⟩ := G.coboundary (W := I) (fun u x ⟨g, hg⟩ => ⟨_, hg.conj G hL u⟩)
    (vcoc_vv G.mod I) (L := L + 1) fun g hg => ⟨g, Vv.zero_layer G hg⟩
  have : x ∈ I := by rw [G.dense I w hw]; trivial
  exact this

/-- Every digit is attained in every layer. -/
theorem full {L j : ℕ} (hj : j < L) (x : RVec p M.n) : ∃ g, Vv M p L j g x := by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · exact G.full_zero _ x
  obtain ⟨y, rfl⟩ := G.vf x
  choose u hu using fun k => G.full_zero L (y k)
  choose g hg hl using fun k : Fin M.𝔤.D => G.exists_lv hj1 (cv (Pi.single k 1 : ZVec M.𝔤.D))
  exact ⟨_, Vv.ofFn_prod G (f := fun k => ⁅g k, u k⁆) hj fun k =>
    (hu k).deep G hj1 hj (hg k) (hl k)⟩

end AGood
end Model

end

end Expansion
