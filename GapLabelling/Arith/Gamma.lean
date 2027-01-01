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

public import GapLabelling.Arith.Sym
public import GapLabelling.Arith.Area

@[expose] public section

section
/-!
# The bound on the allowed group

`Delta` is the group of reals `r` such that `NN² Φ(r)` is an integer, where
`Φ(x + ∑ y_q o_q + quadratic terms) = λ(x) + ½ ∑ λ(tau q * y_q)`, and `phi = NN² Φ`.
-/

noncomputable section

namespace GapLabelling.Arith

open GapLabelling.Shared Finset MeasureTheory

lemma emb_dl (i j : Fin 9) : emb (dl i j) = ndet i j := emb_odet _ _

lemma emb_inv {i j : Fin 9} (h : i ≠ j) : emb (inv i j) = NN / ndet i j := by
  rw [eq_div_iff (ndet_ne_zero h), ← emb_dl, mul_comm, ← emb_mul, cert_inv i j h, emb_oint]

/-! ### Simplicity -/

def aff (k : Ord) (l : Line) : Sym := Pi.single cst (omul k l.2) + Pi.single (lin l.1) k

lemma ev_aff (k : Ord) (l : Line) : ev (aff k l) = emb k * lev off l := by
  simp only [aff, map_add, ev_cst, ev_lin, emb_mul, lev]; ring

lemma aff_lin (k : Ord) (l : Line) (q : Fin 9) : aff k l (lin q) = if q = l.1 then k else 0 := by
  simp [aff, cst, lin, Pi.single_apply]

lemma dl_ne_zero {i j : Fin 9} (h : i ≠ j) : dl i j ≠ 0 := fun e =>
  ndet_ne_zero h (by rw [← emb_dl, e, emb_zero])

lemma fam_ne_of_side {l k : Line} {p : Pl} (hl : side off l p = 0) (hk : side off k p = 0)
    (hne : k ≠ l) : k.1 ≠ l.1 := by
  intro e
  rw [side_eq] at hl hk
  rw [e] at hk
  exact hne (Prod.ext e (emb_injective (by unfold lev at hl hk; rw [e] at hk; linarith)))

lemma simple_off : Simple off := by
  intro l m k hlm hkl hkm h
  have h1 := side_meet_left off hlm
  have h2 := side_meet_right off hlm
  have a1 := fam_ne_of_side h1 h hkl
  have a2 := fam_ne_of_side h2 h hkm
  set S := aff (dl k.1 m.1) l + aff (dl l.1 k.1) m + aff (-dl l.1 m.1) k
  have hD := ndet_ne_zero hlm
  have hS : ev S = 0 := by
    have : ndet l.1 m.1 * side off k (meet off l m) = 0 := by rw [h, mul_zero]
    rw [← this]
    simp only [S, map_add, ev_aff, emb_neg, emb_dl, side_eq, meet]
    field_simp
    unfold ndet; ring
  have key := (ev_eq_zero hS).2
  simp only [S, Pi.add_apply, aff_lin] at key
  have hbig : ∀ i j k : Fin 9, i ≠ j → k ≠ i → k ≠ j → 2 ≤ i.val ∨ 2 ≤ j.val ∨ 2 ≤ k.val := by
    decide
  rcases hbig _ _ _ hlm a1 a2 with hb | hb | hb
  · exact dl_ne_zero a2 (by simpa [hlm, a1.symm] using key _ hb)
  · exact dl_ne_zero a1.symm (by simpa [hlm.symm, a2.symm] using key _ hb)
  · exact dl_ne_zero hlm (by simpa [a1, a2] using key _ hb)

/-! ### Corners -/

/-- `NN² · 2 (pot l v - pot m v)` at `v = meet l m`. -/
def csym (l m : Line) : Sym :=
  sq (omul (dl l.1 m.1) (omul (ca l.1 m.1) (omul (inv l.1 m.1) (inv l.1 m.1)))) l.1 l.2 l.1 l.2
    + sq ((2 : ℤ) • omul (dl l.1 m.1) (omul (inv l.1 m.1) (inv l.1 m.1))) l.1 l.2 m.1 m.2
    + sq (omul (dl l.1 m.1) (omul (ca m.1 l.1) (omul (inv l.1 m.1) (inv l.1 m.1)))) m.1 m.2 m.1 m.2

lemma smul_omul (n : ℤ) (x y : Ord) : omul (n • x) y = n • omul x y := by
  rw [omul_comm, omul_smul, omul_comm]

lemma psi_csym {l m : Line} (h : l.1 ≠ m.1) : psi (csym l m) = 2 * corner l.1 m.1 l.2 m.2 := by
  have hw := cert_inv _ _ h
  simp only [csym, corner, map_add, psi_sq]
  generalize dl l.1 m.1 = d at hw ⊢
  generalize inv l.1 m.1 = w at hw ⊢
  generalize ca l.1 m.1 = A
  generalize ca m.1 l.1 = B
  generalize tau l.1 = t
  generalize tau m.1 = u
  generalize l.2 = a
  generalize m.2 = b
  have k1 : ∀ A a, omul (omul d (omul A (omul w w))) (omul a a) =
      omul d (omul A (omul (omul w a) (omul w a))) := fun A a => emb_injective (by simp; ring)
  have k2 : ∀ A a, omul (omul d (omul A (omul w w))) a = NN • omul A (omul w a) := fun A a => by
    rw [← omul_oint, ← hw]; exact emb_injective (by simp; ring)
  have k3 : omul (omul d (omul w w)) (omul a b) = omul d (omul (omul w a) (omul w b)) :=
    emb_injective (by simp; ring)
  have k4 : ∀ a, omul (omul d (omul w w)) a = NN • omul w a := fun a => by
    rw [← omul_oint, ← hw]; exact emb_injective (by simp; ring)
  simp only [k1, k2, k3, k4, smul_omul, omul_smul, omul_add, lam_add, lam_smul]
  ring

lemma base_eq (l : Line) :
    base off l = (lev off l * emb (bdir l.1).1, lev off l * emb (bdir l.1).2) := by
  unfold base bdir; split_ifs <;> simp

lemma two_pot {l m : Line} (h : l.1 ≠ m.1) :
    ndet l.1 m.1 * (2 * (pot off l (meet off l m) - pot off m (meet off l m))) =
      emb (ca l.1 m.1) * (lev off l * lev off l) + 2 * (lev off l * lev off m)
        + emb (ca m.1 l.1) * (lev off m * lev off m) := by
  have hD := ndet_ne_zero h
  have s1 : emb (ca l.1 l.1) = -1 := by rw [cert_self]; simp
  have s2 : emb (ca m.1 m.1) = -1 := by rw [cert_self]; simp
  simp only [ca, dd, emb_odet, emb_neg] at s1 s2 ⊢
  simp only [pot, base_eq, meet]
  generalize lev off l = c
  generalize lev off m = d
  field_simp
  linear_combination (-(c * d)) * s1 + (-(c * d)) * s2

lemma ev_csym {l m : Line} (h : l.1 ≠ m.1) :
    ev (csym l m) = 2 * (NN : ℝ) ^ 2 * (pot off l (meet off l m) - pot off m (meet off l m)) := by
  have hD := ndet_ne_zero h
  have : 2 * (NN : ℝ) ^ 2 * (pot off l (meet off l m) - pot off m (meet off l m)) =
      (NN : ℝ) ^ 2 / ndet l.1 m.1 *
        (ndet l.1 m.1 * (2 * (pot off l (meet off l m) - pot off m (meet off l m)))) := by
    field_simp
  rw [this, two_pot h]
  simp only [csym, map_add, ev_sq, emb_mul, emb_smul, emb_dl, emb_inv h, lev]
  push_cast
  field_simp

/-! ### The group -/

/-- `phi r = z`, i.e. `NN² Φ(r) = z`. -/
def Holds (r : ℝ) (z : ℤ) : Prop :=
  ∃ S : Sym, 2 * (NN : ℝ) ^ 2 * r = ev S ∧ psi S = 4 * z

lemma Holds.unique {r : ℝ} {z z' : ℤ} (h : Holds r z) (h' : Holds r z') : z = z' := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨T, h3, h4⟩ := h'
  have := psi_congr (h1.symm.trans h3)
  omega

lemma Holds.add {r r' : ℝ} {z z' : ℤ} (h : Holds r z) (h' : Holds r' z') : Holds (r + r') (z + z') := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨T, h3, h4⟩ := h'
  exact ⟨S + T, by rw [map_add, ← h1, ← h3]; ring, by rw [map_add, h2, h4]; ring⟩

lemma Holds.neg {r : ℝ} {z : ℤ} (h : Holds r z) : Holds (-r) (-z) := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨-S, by rw [map_neg, ← h1]; ring, by rw [map_neg, h2]; ring⟩

lemma Holds.zero : Holds 0 0 := ⟨0, by simp, by simp⟩

lemma Holds.zsmul {r : ℝ} {z : ℤ} (h : Holds r z) (n : ℤ) : Holds (n * r) (n * z) := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨n • S, by rw [map_zsmul, ← h1, zsmul_eq_mul]; ring, by rw [map_zsmul, h2]; simp; ring⟩

lemma Holds.sum {ι : Type*} (s : Finset ι) {r : ι → ℝ} {z : ι → ℤ} (h : ∀ i ∈ s, Holds (r i) (z i)) :
    Holds (∑ i ∈ s, r i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Holds.zero
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- On `𝒪`, `phi = NN² λ`. -/
lemma holds_emb (x : Ord) : Holds (emb x) (NN ^ 2 * lam x) :=
  ⟨Pi.single cst ((2 * NN ^ 2) • x), by rw [ev_cst, emb_smul]; push_cast; ring,
    by rw [psi_cst, lam_smul]; ring⟩

/-- Evaluation on any multiple of a symbolic expression. -/
lemma holds_of_sym {r : ℝ} {z k : ℤ} (S : Sym) (h1 : 2 * (NN : ℝ) ^ 2 * r = k * ev S)
    (h2 : k * psi S = 4 * z) : Holds r z :=
  ⟨k • S, by rw [h1, map_zsmul, zsmul_eq_mul], by rw [map_zsmul, smul_eq_mul, h2]⟩

/-- Conversely, the value on any rational multiple of a symbolic expression. -/
lemma Holds.eq_of_sym {r : ℝ} {z k : ℤ} (h : Holds r z) (S : Sym) (hk : (k : ℝ) * r = ev S) :
    2 * k * z = NN ^ 2 * psi S := by
  obtain ⟨T, h1, h2⟩ := h
  have := psi_congr (s := k • T) (t := (2 * NN ^ 2) • S) (by
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, ← h1, ← hk]; push_cast; ring)
  rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, h2] at this
  linarith

/-- The overgroup of the area group. -/
def Delta : AddSubgroup ℝ where
  carrier := {r | ∃ z, Holds r z}
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  zero_mem' := ⟨_, Holds.zero⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩

lemma mem_Delta {r : ℝ} : r ∈ Delta ↔ ∃ z, Holds r z := Iff.rfl

/-- The functional `NN² Φ : Delta → ℤ`. -/
def phi : Delta →+ ℤ where
  toFun r := (mem_Delta.mp r.2).choose
  map_zero' := (mem_Delta.mp (0 : Delta).2).choose_spec.unique Holds.zero
  map_add' r r' := (mem_Delta.mp (r + r').2).choose_spec.unique
    (Holds.add (mem_Delta.mp r.2).choose_spec (mem_Delta.mp r'.2).choose_spec)

lemma holds_phi (r : Delta) : Holds r (phi r) := (mem_Delta.mp r.2).choose_spec

lemma Holds.phi_eq {r : ℝ} {z : ℤ} (h : Holds r z) : phi ⟨r, z, h⟩ = z :=
  (holds_phi _).unique h

/-! ### Containment -/

lemma sum_oriented {L : Finset Line} {n : Line → Line → ℤ} (hn : IsFlow L n) :
    ∑ l ∈ L, ∑ m ∈ L, (n l m : ℝ) * pot off l (meet off l m) =
      ∑ l ∈ L, ∑ m ∈ L, if l.1 < m.1 then
        (n l m : ℝ) * (pot off l (meet off l m) - pot off m (meet off l m)) else 0 := by
  have hsplit : ∀ l ∈ L, ∀ m ∈ L, (n l m : ℝ) * pot off l (meet off l m) =
      (if l.1 < m.1 then (n l m : ℝ) * pot off l (meet off l m) else 0) +
      (if m.1 < l.1 then (n l m : ℝ) * pot off l (meet off l m) else 0) := by
    intro l _ m _
    rcases lt_trichotomy l.1 m.1 with h | h | h
    · simp [h, h.not_gt]
    · have : n l m = 0 := by by_contra hc; exact (hn.supp l m hc).2.2 h
      simp [h, this]
    · simp [h, h.not_gt]
  rw [sum_congr rfl fun l hl => sum_congr rfl (hsplit l hl)]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun l => fun m => if m.1 < l.1 then (n l m : ℝ) * pot off l (meet off l m) else 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [hn.anti m l, meet_comm off h.ne']; push_cast; ring
  · simp

lemma even_flow {L : Finset Line} {n : Line → Line → ℤ} (hn : IsFlow L n) :
    Even (∑ l ∈ L, ∑ m ∈ L, if l.1 < m.1 then n l m * corner l.1 m.1 l.2 m.2 else 0) := by
  rw [even_iff_two_dvd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let α : Line → ZMod 2 := fun l => pr (omg l.1) l.2
  have h0 : ∑ l ∈ L, ∑ m ∈ L, (n l m : ZMod 2) * α l = 0 :=
    sum_eq_zero fun l _ => by rw [← sum_mul, ← Int.cast_sum, hn.div]; simp
  rw [← h0]
  have hsplit : ∀ l ∈ L, ∀ m ∈ L, (n l m : ZMod 2) * α l =
      (if l.1 < m.1 then (n l m : ZMod 2) * α l else 0) +
      (if m.1 < l.1 then (n l m : ZMod 2) * α l else 0) := by
    intro l _ m _
    rcases lt_trichotomy l.1 m.1 with h | h | h
    · simp [h, h.not_gt]
    · have : n l m = 0 := by by_contra hc; exact (hn.supp l m hc).2.2 h
      simp [h, this]
    · simp [h, h.not_gt]
  conv_rhs => rw [sum_congr rfl fun l hl => sum_congr rfl (hsplit l hl)]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun l => fun m => if m.1 < l.1 then (n l m : ZMod 2) * α l else 0),
    ← sum_add_distrib]
  push_cast
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [corner_parity h.ne, hn.anti m l]; simp only [α]; push_cast; rw [zmod2_neg]; ring
  · simp

/-- `2 phi` of the area of a flow. -/
def flowVal (L : Finset Line) (n : Line → Line → ℤ) : ℤ :=
  ∑ l ∈ L, ∑ m ∈ L, if l.1 < m.1 then n l m * corner l.1 m.1 l.2 m.2 else 0

lemma holds_flow {L : Finset Line} {n : Line → Line → ℤ} (hn : IsFlow L n) {z : ℤ}
    (hz : flowVal L n = z + z) :
    Holds (∑ l ∈ L, ∑ m ∈ L, (n l m : ℝ) * pot off l (meet off l m)) z := by
  refine ⟨∑ l ∈ L, ∑ m ∈ L, if l.1 < m.1 then n l m • csym l m else 0, ?_, ?_⟩
  · rw [sum_oriented hn, map_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rw [map_zsmul, ev_csym h.ne, zsmul_eq_mul]; ring
    · simp
  · have : psi (∑ l ∈ L, ∑ m ∈ L, if l.1 < m.1 then n l m • csym l m else 0) =
        2 * flowVal L n := by
      rw [flowVal, map_sum, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      split_ifs with h
      · rw [map_zsmul, psi_csym h.ne, smul_eq_mul]; ring
      · simp
    rw [this, hz]; ring

lemma mem_Delta_of_flow {L : Finset Line} {n : Line → Line → ℤ} (hn : IsFlow L n) :
    (∑ l ∈ L, ∑ m ∈ L, (n l m : ℝ) * pot off l (meet off l m)) ∈ Delta :=
  let ⟨z, hz⟩ := even_flow hn
  ⟨z, holds_flow hn hz⟩

lemma areaGroup_le : areaGroup off ≤ Delta := by
  rw [areaGroup, AddSubgroup.closure_le]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨L, n, hn, e⟩ := exists_flow simple_off hf
  rw [e]
  exact mem_Delta_of_flow hn

/-- The bound on the area group holds for the offsets `off` and the group `Delta`. -/
theorem gammaBound : GammaBound :=
  ⟨off, Delta, phi, NN ^ 2, off_zero, off_one, odd_NN.pow, areaGroup_le,
    fun g h => ⟨⟨_, holds_emb _⟩, (holds_emb (odet g h)).phi_eq⟩⟩

end GapLabelling.Arith
end
end
