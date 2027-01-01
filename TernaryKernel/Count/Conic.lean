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

public import Mathlib

/-!
# Exponential sums over the conic `x² + D y² = b`

An elementary bound `‖S‖ ^ 4 ≤ C q ^ 3` for the Fourier transform `S` of the conic over `ZMod q`,
obtained from the fourth moment and the action of similarities. It takes the place of Weil's bound for Kloosterman sums in Lemma 8.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace PlaneLib.Conic

open Finset ComplexConjugate

variable {q : ℕ} [hq : Fact q.Prime]

/-- The standard additive character. -/
noncomputable def ψ (t : ZMod q) : ℂ := ZMod.stdAddChar t

lemma ψ_add (s t : ZMod q) : ψ (s + t) = ψ s * ψ t := AddChar.map_add_eq_mul _ _ _

lemma ψ_zero : ψ (0 : ZMod q) = 1 := AddChar.map_zero_eq_one _

lemma conj_ψ (t : ZMod q) : conj (ψ t) = ψ (-t) := by
  have h1 : ‖ψ t‖ = 1 := by simp [ψ, ZMod.stdAddChar_apply]
  have h2 : ψ t * conj (ψ t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  have h3 : ψ t * ψ (-t) = 1 := by rw [← ψ_add, add_neg_cancel, ψ_zero]
  have h0 : ψ t ≠ 0 := by intro h; rw [h] at h1; simp at h1
  exact mul_left_cancel₀ h0 (h2.trans h3.symm)

lemma sum_ψ (t : ZMod q) : ∑ u : ZMod q, ψ (u * t) = if t = 0 then (q : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := q)) t
    (ZMod.isPrimitive_stdAddChar q)
  simpa [ψ] using this

lemma normSq_sum {α : Type*} (s : Finset α) (f : α → ZMod q) :
    ((‖∑ i ∈ s, ψ (f i)‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, ψ (f i - f j) := by
  have : ((‖∑ i ∈ s, ψ (f i)‖ ^ 2 : ℝ) : ℂ) = (∑ i ∈ s, ψ (f i)) * conj (∑ i ∈ s, ψ (f i)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, map_sum, sum_mul_sum]
  simp only [conj_ψ, ← ψ_add, sub_eq_add_neg]

variable (D : ZMod q)

/-- The form. -/
def nrm (z : ZMod q × ZMod q) : ZMod q := z.1 ^ 2 + D * z.2 ^ 2

/-- The associated bilinear form. -/
def bil (w z : ZMod q × ZMod q) : ZMod q := w.1 * z.1 + D * w.2 * z.2

def mul (g z : ZMod q × ZMod q) : ZMod q × ZMod q :=
  (g.1 * z.1 - D * g.2 * z.2, g.1 * z.2 + g.2 * z.1)

def cj (z : ZMod q × ZMod q) : ZMod q × ZMod q := (z.1, -z.2)

lemma nrm_mul (g z : ZMod q × ZMod q) : nrm D (mul D g z) = nrm D g * nrm D z := by
  simp only [nrm, mul]; ring

lemma nrm_cj (z : ZMod q × ZMod q) : nrm D (cj z) = nrm D z := by simp [nrm, cj]

lemma bil_mul (g w z : ZMod q × ZMod q) : bil D (mul D g w) z = bil D w (mul D (cj g) z) := by
  simp only [bil, mul, cj]; ring

lemma mul_cj_mul (g z : ZMod q × ZMod q) :
    mul D (cj g) (mul D g z) = (nrm D g * z.1, nrm D g * z.2) := by
  simp only [mul, cj, nrm, Prod.mk.injEq]; constructor <;> ring

lemma mul_comm' (g z : ZMod q × ZMod q) : mul D g z = mul D z g := by
  simp only [mul, Prod.mk.injEq]; constructor <;> ring

variable {D}

lemma mul_inj {g : ZMod q × ZMod q} (hg : nrm D g ≠ 0) : Function.Injective (mul D g) := by
  intro z z' h
  have := congrArg (mul D (cj g)) h
  rw [mul_cj_mul, mul_cj_mul, Prod.mk.injEq] at this
  exact Prod.ext (mul_left_cancel₀ hg this.1) (mul_left_cancel₀ hg this.2)

lemma card_le_two {α : Type*} (s : Finset α)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x = y ∨ x = z ∨ y = z) : s.card ≤ 2 := by
  by_contra hc
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := two_lt_card.1 (not_le.1 hc)
  rcases h x hx y hy z hz with h | h | h <;> contradiction

lemma sq_three {x y z : ZMod q} (h1 : x ^ 2 = y ^ 2) (h2 : x ^ 2 = z ^ 2) :
    x = y ∨ x = z ∨ y = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact Or.inl h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h' | h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr (neg_injective (h.symm.trans h')))

lemma card_fiber_le (b : ZMod q) (y : ZMod q) :
    (univ.filter fun z : ZMod q × ZMod q => nrm D z = b ∧ z.2 = y).card ≤ 2 := by
  refine card_le_two _ fun u hu v hv w hw => ?_
  obtain ⟨hu1, rfl⟩ := (mem_filter.1 hu).2
  obtain ⟨hv, hv2⟩ := (mem_filter.1 hv).2
  obtain ⟨hw, hw2⟩ := (mem_filter.1 hw).2
  simp only [nrm, hv2, hw2] at hu1 hv hw
  rcases sq_three (x := u.1) (y := v.1) (z := w.1) (by linear_combination hu1 - hv)
    (by linear_combination hu1 - hw) with h | h | h
  · exact Or.inl (Prod.ext h hv2.symm)
  · exact Or.inr (Or.inl (Prod.ext h hw2.symm))
  · exact Or.inr (Or.inr (Prod.ext h (hv2.trans hw2.symm)))

lemma card_level_le (b : ZMod q) :
    (univ.filter fun z : ZMod q × ZMod q => nrm D z = b).card ≤ 2 * q := by
  have := card_le_mul_card_image_of_maps_to (f := fun z : ZMod q × ZMod q => z.2)
    (s := univ.filter fun z : ZMod q × ZMod q => nrm D z = b) (t := univ)
    (fun _ _ => mem_univ _) 2 fun y _ => by
      rw [filter_filter]; exact card_fiber_le b y
  simpa using this

variable (D) in
/-- The conic. -/
def con (b : ZMod q) : Finset (ZMod q × ZMod q) := univ.filter fun z => nrm D z = b

lemma mem_con {b : ZMod q} {z : ZMod q × ZMod q} : z ∈ con D b ↔ nrm D z = b := by simp [con]

/-- Two distinct translates of the conic meet in at most two points. -/
lemma card_rep_le (hD : D ≠ 0) (h2 : (2 : ZMod q) ≠ 0) {b : ZMod q} (hb : b ≠ 0)
    {s : ZMod q × ZMod q} (hs : s ≠ 0) :
    ((con D b).filter fun z => s - z ∈ con D b).card ≤ 2 := by
  have key : ∀ z : ZMod q × ZMod q, nrm D z = b → nrm D (s - z) = b →
      2 * (mul D (cj s) z).1 = nrm D s := by
    intro z h1 h3
    simp only [nrm, mul, cj, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination h1 - h3
  by_cases hn : nrm D s = 0
  · refine (card_le_two _ fun z hz _ _ _ _ => ?_)
    simp only [mem_filter, mem_con] at hz
    exfalso
    have k := key z hz.1 hz.2
    rw [hn] at k
    have k1 : (mul D (cj s) z).1 = 0 := (mul_eq_zero.1 k).resolve_left h2
    have k2 : nrm D (mul D (cj s) z) = 0 := by rw [nrm_mul, nrm_cj, hn, zero_mul]
    simp only [nrm, k1] at k2
    have k3 : (mul D (cj s) z).2 = 0 := by
      have : D * (mul D (cj s) z).2 ^ 2 = 0 := by linear_combination k2
      exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 this).resolve_left hD)
    have k4 : mul D z (cj s) = mul D z 0 := by
      rw [mul_comm']; exact Prod.ext (by simpa [mul] using k1) (by simpa [mul] using k3)
    have k5 := mul_inj (by rwa [hz.1]) k4
    apply hs
    have := congrArg cj k5
    simpa [cj, Prod.ext_iff] using this
  · have hn' : nrm D (cj s) ≠ 0 := by rwa [nrm_cj]
    refine card_le_two _ fun u hu v hv w hw => ?_
    simp only [mem_filter, mem_con] at hu hv hw
    have ku := key u hu.1 hu.2
    have kv := key v hv.1 hv.2
    have kw := key w hw.1 hw.2
    have nu := nrm_mul D (cj s) u
    have nv := nrm_mul D (cj s) v
    have nw := nrm_mul D (cj s) w
    rw [hu.1] at nu; rw [hv.1] at nv; rw [hw.1] at nw
    have e1 := mul_left_cancel₀ h2 (ku.trans kv.symm)
    have e2 := mul_left_cancel₀ h2 (ku.trans kw.symm)
    simp only [nrm] at nu nv nw
    rw [← e1] at nv; rw [← e2] at nw
    have f1 : (mul D (cj s) u).2 ^ 2 = (mul D (cj s) v).2 ^ 2 :=
      mul_left_cancel₀ hD (by linear_combination nu - nv)
    have f2 : (mul D (cj s) u).2 ^ 2 = (mul D (cj s) w).2 ^ 2 :=
      mul_left_cancel₀ hD (by linear_combination nu - nw)
    rcases sq_three f1 f2 with h | h | h
    · exact Or.inl (mul_inj hn' (Prod.ext e1 h))
    · exact Or.inr (Or.inl (mul_inj hn' (Prod.ext e2 h)))
    · exact Or.inr (Or.inr (mul_inj hn' (Prod.ext (e1.symm.trans e2) h)))

lemma sum_bil (hD : D ≠ 0) (z : ZMod q × ZMod q) :
    ∑ w : ZMod q × ZMod q, ψ (bil D w z) = if z = 0 then (q : ℂ) ^ 2 else 0 := by
  have : ∀ w : ZMod q × ZMod q, ψ (bil D w z) = ψ (w.1 * z.1) * ψ (w.2 * (D * z.2)) := by
    intro w; rw [← ψ_add]; congr 1; simp only [bil]; ring
  simp only [this]
  rw [Fintype.sum_prod_type]
  simp only
  rw [← sum_mul_sum univ univ (fun u => ψ (u * z.1)) (fun u => ψ (u * (D * z.2))), sum_ψ, sum_ψ]
  obtain ⟨x, y⟩ := z
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, hD, sq]

variable (D) in
/-- The exponential sum. -/
noncomputable def S (b : ZMod q) (w : ZMod q × ZMod q) : ℂ := ∑ z ∈ con D b, ψ (bil D w z)

lemma bil_sub (w z z' : ZMod q × ZMod q) : bil D w (z - z') = bil D w z - bil D w z' := by
  simp only [bil, Prod.fst_sub, Prod.snd_sub]; ring

/-- The fourth moment. -/
lemma moment_le (hD : D ≠ 0) (h2 : (2 : ZMod q) ≠ 0) {b : ZMod q} (hb : b ≠ 0) :
    ∑ w, ‖S D b w‖ ^ 4 ≤ 12 * (q : ℝ) ^ 4 := by
  set C := con D b
  set T := C ×ˢ C
  let d : (ZMod q × ZMod q) × (ZMod q × ZMod q) → ZMod q × ZMod q := fun p => p.1 - p.2
  have h4 : ∀ w, ((‖S D b w‖ ^ 4 : ℝ) : ℂ) =
      ∑ p ∈ T, ∑ p' ∈ T, ψ (bil D w (d p - d p')) := by
    intro w
    have : ‖S D b w‖ ^ 4 = ‖∑ p ∈ T, ψ (bil D w (d p))‖ ^ 2 := by
      have e : ∑ p ∈ T, ψ (bil D w (d p)) = ((‖S D b w‖ ^ 2 : ℝ) : ℂ) := by
        rw [S, normSq_sum, sum_product]
        simp only [d, bil_sub, C]
      rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    rw [this, normSq_sum]
    simp only [bil_sub]
  set E := ∑ p ∈ T, (T.filter fun p' => d p - d p' = 0).card with hE
  have hsum : ((∑ w, ‖S D b w‖ ^ 4 : ℝ) : ℂ) = (((q : ℝ) ^ 2 * E : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h4]
    rw [sum_comm]
    have : ∀ p ∈ T, ∑ w, ∑ p' ∈ T, ψ (bil D w (d p - d p')) =
        (q : ℂ) ^ 2 * (T.filter fun p' => d p - d p' = 0).card := by
      intro p _
      rw [sum_comm]
      simp only [sum_bil hD]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl this, ← mul_sum, hE]
    push_cast; rfl
  rw [Complex.ofReal_injective hsum]
  have hfib : ∀ s, (T.filter fun p' => s - d p' = 0).card =
      (C.filter fun z => s - z ∈ C).card := by
    intro s
    -- p'.1 - p'.2 = s; use z = -p'.2 so that s - z = p'.1
    refine card_nbij' (fun p' => -p'.2) (fun z => (s - z, -z)) ?_ ?_ ?_ ?_
    · intro p' hp
      simp only [coe_filter, Set.mem_setOf_eq, T, mem_product, d, sub_eq_zero] at hp ⊢
      obtain ⟨⟨h1, h3⟩, rfl⟩ := hp
      refine ⟨?_, by simpa using h1⟩
      rw [mem_con] at h3 ⊢; simpa [nrm] using h3
    · intro z hz
      simp only [coe_filter, Set.mem_setOf_eq, T, mem_product, d] at hz ⊢
      refine ⟨⟨hz.2, ?_⟩, by simp⟩
      have := hz.1
      rw [mem_con] at this ⊢; simpa [nrm] using this
    · intro p' hp
      simp only [coe_filter, Set.mem_setOf_eq, d, sub_eq_zero] at hp
      obtain ⟨_, rfl⟩ := hp
      simp
    · intro z _; simp
  have hC : C.card ≤ 2 * q := card_level_le b
  have hzero : (T.filter fun p => d p = 0).card ≤ C.card := by
    rw [show (T.filter fun p => d p = 0) = T.filter fun p => 0 - d p = 0 by simp, hfib]
    exact card_filter_le _ _
  have hEle : E ≤ 3 * C.card ^ 2 := by
    have : E ≤ ∑ p ∈ T, (2 + if d p = 0 then C.card else 0) := by
      refine sum_le_sum fun p _ => ?_
      rw [hfib]
      split_ifs with h
      · exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
      · exact (card_rep_le hD h2 hb h).trans (Nat.le_add_right _ _)
    refine this.trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have hT : T.card = C.card ^ 2 := by rw [card_product, sq]
    rw [hT]
    nlinarith
  have : E ≤ 12 * q ^ 2 := by nlinarith
  have : (E : ℝ) ≤ 12 * q ^ 2 := by exact_mod_cast this
  calc (q : ℝ) ^ 2 * E ≤ (q : ℝ) ^ 2 * (12 * q ^ 2) := by gcongr
    _ = _ := by ring

lemma S_mul {g : ZMod q × ZMod q} (hg : nrm D g ≠ 0) (b : ZMod q) (w : ZMod q × ZMod q) :
    S D (b / nrm D g) (mul D g w) = S D b w := by
  unfold S
  have hg' : nrm D (cj g) ≠ 0 := by rwa [nrm_cj]
  have himg : (con D (b / nrm D g)).image (mul D (cj g)) = con D b := by
    ext z
    rw [mem_image, mem_con]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [nrm_mul, nrm_cj, mem_con.1 hu]; field_simp
    · intro hz
      obtain ⟨u, rfl⟩ := Finite.injective_iff_surjective.1 (mul_inj hg') z
      refine ⟨u, mem_con.2 ?_, rfl⟩
      rw [nrm_mul, nrm_cj] at hz
      rw [← hz]; field_simp
  rw [← himg, sum_image fun _ _ _ _ h => mul_inj hg' h]
  simp only [bil_mul]

/-- Isotropic frequencies. -/
lemma S_iso (hD : D ≠ 0) (h2 : (2 : ZMod q) ≠ 0) {b : ZMod q} (hb : b ≠ 0)
    {w : ZMod q × ZMod q} (hw : w ≠ 0) (hn : nrm D w = 0) : S D b w = -1 := by
  obtain ⟨α, β⟩ := w
  simp only [nrm] at hn
  have hα : α ≠ 0 := by
    rintro rfl
    have : β = 0 := by simpa [hD] using hn
    exact hw (by simp [this])
  have hβ : β ≠ 0 := by
    rintro rfl
    exact hα (by simpa using hn)
  have hprod : ∀ z : ZMod q × ZMod q,
      bil D (α, β) z * bil D (α, -β) z = α ^ 2 * nrm D z := by
    intro z; simp only [bil, nrm]; linear_combination (-(D * z.2 ^ 2)) * hn
  have hrec : ∀ z : ZMod q × ZMod q, z = ((bil D (α, β) z + bil D (α, -β) z) / (2 * α),
      (bil D (α, β) z - bil D (α, -β) z) / (2 * D * β)) := by
    intro z; ext <;> simp only [bil] <;> field_simp <;> ring
  have hne : ∀ z ∈ con D b, bil D (α, β) z ≠ 0 := by
    intro z hz h
    have := hprod z
    rw [h, zero_mul, mem_con.1 hz] at this
    exact mul_ne_zero (pow_ne_zero 2 hα) hb this.symm
  have : S D b (α, β) = ∑ t ∈ univ.erase (0 : ZMod q), ψ t := by
    refine sum_nbij (bil D (α, β)) (fun z hz => mem_erase.2 ⟨hne z hz, mem_univ _⟩) ?_ ?_
      (fun _ _ => rfl)
    · intro z hz z' hz' h
      have h' : bil D (α, β) z = bil D (α, β) z' := h
      have p1 := hprod z
      have p2 := hprod z'
      rw [mem_con.1 hz] at p1
      rw [mem_con.1 hz', ← h'] at p2
      have h'' := mul_left_cancel₀ (hne z hz) (p1.trans p2.symm)
      rw [hrec z, hrec z', h', h'']
    · intro t ht
      have ht0 : t ≠ 0 := (mem_erase.1 ht).1
      set m := α ^ 2 * b / t with hm
      let z : ZMod q × ZMod q := ((t + m) / (2 * α), (t - m) / (2 * D * β))
      have l1 : bil D (α, β) z = t := by simp only [z, bil]; field_simp; ring
      have l2 : bil D (α, -β) z = m := by simp only [z, bil]; field_simp; ring
      refine ⟨z, mem_con.2 ?_, l1⟩
      have := hprod z
      rw [l1, l2, hm, mul_div_cancel₀ _ ht0] at this
      exact (mul_left_cancel₀ (pow_ne_zero 2 hα) this).symm
  rw [this, sum_erase_eq_sub (mem_univ _)]
  have := sum_ψ (1 : ZMod q)
  simp only [mul_one, one_ne_zero, if_false] at this
  rw [this, ψ_zero]; ring

lemma card_aniso_ge (hq3 : 3 ≤ q) :
    (q : ℝ) ^ 2 ≤ 3 * (univ.filter fun g : ZMod q × ZMod q => nrm D g ≠ 0).card := by
  have h1 := card_level_le (D := D) 0
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod q × ZMod q)))
    fun g => nrm D g = 0
  simp only [card_univ, Fintype.card_prod, ZMod.card] at h3
  have : q ^ 2 ≤ 3 * (univ.filter fun g : ZMod q × ZMod q => nrm D g ≠ 0).card := by
    simp only [ne_eq]
    have : 3 * q ≤ q * q := Nat.mul_le_mul_right _ hq3
    rw [sq]; omega
  exact_mod_cast this

/-- The pointwise bound. -/
lemma S_pow_four_le (hD : D ≠ 0) (h2 : (2 : ZMod q) ≠ 0) {b : ZMod q} (hb : b ≠ 0)
    {w : ZMod q × ZMod q} (hw : w ≠ 0) : ‖S D b w‖ ^ 4 ≤ 36 * (q : ℝ) ^ 3 := by
  have hq3 : 3 ≤ q := by
    have := hq.out.two_le
    by_contra h
    obtain rfl : q = 2 := by omega
    exact h2 rfl
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.out.one_lt.le
  by_cases hn : nrm D w = 0
  · rw [S_iso hD h2 hb hw hn]
    simp only [norm_neg, norm_one, one_pow]
    have : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ hq1
    linarith
  set G := univ.filter fun g : ZMod q × ZMod q => nrm D g ≠ 0
  let φ : ZMod q × ZMod q → ZMod q × (ZMod q × ZMod q) := fun g => (b / nrm D g, mul D g w)
  let U : Finset (ZMod q × (ZMod q × ZMod q)) := univ.erase 0 ×ˢ univ
  have hinj : Set.InjOn φ G := by
    intro g _ g' _ h
    have := congrArg Prod.snd h
    simp only [φ] at this
    rw [mul_comm' D g, mul_comm' D g'] at this
    exact mul_inj hn this
  have hsub : G.image φ ⊆ U := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hu
    exact mem_product.2 ⟨mem_erase.2 ⟨div_ne_zero hb (mem_filter.1 hg).2, mem_univ _⟩,
      mem_univ _⟩
  have h1 : (G.card : ℝ) * ‖S D b w‖ ^ 4 ≤ ∑ u ∈ U, ‖S D u.1 u.2‖ ^ 4 := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    rw [sum_image hinj, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun g hg => by simp only [φ, S_mul (mem_filter.1 hg).2]
  have h3 : ∑ u ∈ U, ‖S D u.1 u.2‖ ^ 4 ≤ q * (12 * (q : ℝ) ^ 4) := by
    rw [sum_product]
    refine (sum_le_sum fun b' hb' => moment_le hD h2 (mem_erase.1 hb').1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    gcongr
    have : (univ.erase (0 : ZMod q)).card ≤ q := (card_le_univ _).trans (ZMod.card q).le
    exact_mod_cast this
  have hG := card_aniso_ge (D := D) hq3
  have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hq0
  calc (q : ℝ) ^ 2 * ‖S D b w‖ ^ 4 ≤ 3 * G.card * ‖S D b w‖ ^ 4 := by gcongr
    _ ≤ 3 * (q * (12 * (q : ℝ) ^ 4)) := by rw [mul_assoc]; linarith
    _ = _ := by ring

end PlaneLib.Conic
