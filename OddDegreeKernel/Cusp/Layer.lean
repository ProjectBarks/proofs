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

public import OddDegreeKernel.Prelude

/-! The exponent inequality of the cusp count, part one: one layer of the cusp profile. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace CountPart.Cusp

open Finset

/-- An involution of `{0, …, n-1}`. -/
structure Invol (n : ℕ) (p : ℕ → ℕ) : Prop where
  lt : ∀ i < n, p i < n
  inv : ∀ i < n, p (p i) = i

/-- `(x, y)` is a link of the pattern `p`. -/
def Lnk (p : ℕ → ℕ) (x y : ℕ) : Prop := x < y ∧ y < p x ∧ x < p y

instance (p : ℕ → ℕ) (x y : ℕ) : Decidable (Lnk p x y) := by unfold Lnk; infer_instance

/-- Contribution of the link `(x, y)` to the majorant. -/
def val {α : Type*} [Sub α] (n : ℕ) (p : ℕ → ℕ) (f : ℕ → α) (x y : ℕ) : α :=
  if p x < p y then f (p x) - f y else f (min (p y) (n - 1 - y)) - f x

/-- The majorant of the exponent, as a linear function of the profile `f`. -/
def maj {α : Type*} [AddCommGroup α] (n : ℕ) (p : ℕ → ℕ) (f : ℕ → α) : α :=
  ∑ x ∈ range n, ((if x < p x then f (p x) - f x else 0) +
    ∑ y ∈ range n, if Lnk p x y then val n p f x y else 0)

/-- The profile of layer `K`. -/
def chi (n K i : ℕ) : ℤ := if i < K then -1 else if n - K ≤ i then 1 else 0

/-- Slack of layer `K`. -/
def slack (n : ℕ) (p : ℕ → ℕ) (K : ℕ) : ℤ := (K : ℤ) * ((n : ℤ) - 1 - K) - maj n p (chi n K)

/-- Admissible patterns. -/
structure Adm (n nu : ℕ) (p : ℕ → ℕ) : Prop where
  invol : Invol n p
  le : 2 * nu < n
  cut : ∀ l, 1 ≤ l → l ≤ nu → ∃ i < l, p i < n - l
  rank : 2 * nu + 1 = n → ∀ k ≤ n, ((range k).filter fun i => k ≤ p i).card < nu

def ind (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

/-- Sum over ordered pairs of distinct indices. -/
def pr (n : ℕ) (f g : ℕ → ℤ) : ℤ := ∑ x ∈ range n, ∑ y ∈ range n, if x = y then 0 else f x * g y

def tot (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ x ∈ range n, f x

lemma pr_eq (n : ℕ) (f g : ℕ → ℤ) : pr n f g = tot n f * tot n g - tot n fun x => f x * g x := by
  unfold pr tot
  rw [sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [eq_sub_iff_add_eq, ← sum_erase_add _ _ hx, ← sum_erase_add _ (fun y => f x * g y) hx]
  simp only [ite_true, add_zero]
  congr 1
  exact sum_congr rfl fun y hy => ite_eq_right (ne_of_mem_erase hy).symm

lemma Invol.tot_comp {n : ℕ} {p : ℕ → ℕ} (h : Invol n p) (f : ℕ → ℤ) :
    tot n (fun x => f (p x)) = tot n f :=
  sum_nbij' p p (fun i hi => mem_range.2 (h.lt i (mem_range.1 hi)))
    (fun i hi => mem_range.2 (h.lt i (mem_range.1 hi)))
    (fun i hi => h.inv i (mem_range.1 hi)) (fun i hi => h.inv i (mem_range.1 hi)) (fun _ _ => rfl)

/-! Features of an index in zone `a` whose partner lies in zone `b`. -/
def fF (a b : ℤ) : ℤ := ind (a = -1 ∧ 0 ≤ b)
def fC (a b : ℤ) : ℤ := ind (a = -1 ∧ b = 1)
def fH (a b : ℤ) : ℤ := ind (a = 0 ∧ b = 1)
def fO (a b : ℤ) : ℤ := ind (a = 0 ∧ b = 0)
/-- `t = 1` charges pairs of a low-middle arc with a middle point. -/
def fG (t a b : ℤ) : ℤ := t * fF a b + (1 - t) * fC a b

/-- Bound for the contribution of an ordered pair, doubled over both orders. -/
def U (t a b a' b' : ℤ) : ℤ :=
  fF a b * fF a' b' + fC a b * fC a' b' + fH a b * fH a' b' +
    fC a b * fH a' b' + fH a b * fC a' b' + fG t a b * fO a' b' + fO a b * fG t a' b'

def Zn (a : ℤ) : Prop := a = -1 ∨ a = 0 ∨ a = 1

lemma zn_chi (n K i : ℕ) : Zn (chi n K i) := by unfold Zn chi; split_ifs <;> simp

lemma U_bound {t a b a' b' : ℤ} (ht : t = 0 ∨ t = 1) (h1 : Zn a) (h2 : Zn b) (h3 : Zn a')
    (h4 : Zn b') (e1 : a ≤ a') (e2 : a' ≤ b) (e3 : a ≤ b') :
    (b ≤ b' → b - a' ≤ U t a b a' b') ∧
    (b' ≤ b → (t = 0 → ¬ (a = -1 ∧ b = 0 ∧ a' = 0 ∧ b' = 0)) →
      min b' (-a') - a ≤ U t a b a' b') := by
  unfold U fG fF fC fH fO ind
  rcases ht with rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> rcases h4 with rfl | rfl | rfl <;> norm_num at *

lemma ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by unfold ind; omega

lemma U_nonneg {t a b a' b' : ℤ} (ht : t = 0 ∨ t = 1) : 0 ≤ U t a b a' b' := by
  have h1 := ind_nonneg (a = -1 ∧ 0 ≤ b); have h2 := ind_nonneg (a = -1 ∧ b = 1)
  have h5 := ind_nonneg (a' = -1 ∧ 0 ≤ b'); have h6 := ind_nonneg (a' = -1 ∧ b' = 1)
  have h7 := ind_nonneg (a = 0 ∧ b = 1); have h8 := ind_nonneg (a' = 0 ∧ b' = 1)
  have h9 := ind_nonneg (a' = 0 ∧ b' = 0)
  have h11 := ind_nonneg (a = 0 ∧ b = 0)
  unfold U fG fF fC fH fO
  rcases ht with rfl | rfl <;> positivity

lemma chi_mono {n K i j : ℕ} (h : i ≤ j) : chi n K i ≤ chi n K j := by unfold chi; omega

lemma chi_min (n K u v : ℕ) : chi n K (min u v) = min (chi n K u) (chi n K v) := by
  unfold chi; omega

lemma chi_rev {n K i : ℕ} (hK : 2 * K < n) (hi : i < n) : chi n K (n - 1 - i) = -chi n K i := by
  unfold chi; omega

/-- The witness for a layer of slack zero. -/
def Wit (n : ℕ) (p : ℕ → ℕ) (K z y : ℕ) : Prop :=
  z < K ∧ K ≤ p z ∧ p z < n - K ∧ K ≤ y ∧ K ≤ p y ∧ p y < p z ∧ Lnk p z y

lemma val_le {n K : ℕ} {p : ℕ → ℕ} (hp : Invol n p) (hK : 2 * K < n) {t : ℤ}
    (ht : t = 1 ∨ (t = 0 ∧ ∀ z y, ¬ Wit n p K z y)) {x y : ℕ} (hy : y < n) (hl : Lnk p x y) :
    val n p (chi n K) x y ≤ U t (chi n K x) (chi n K (p x)) (chi n K y) (chi n K (p y)) := by
  obtain ⟨h1, h2, h3⟩ := hl
  have hx' := hp.lt x (by omega); have hy' := hp.lt y hy
  have hne : p x ≠ p y := fun h => by have := hp.inv x (by omega); rw [h, hp.inv y hy] at this; omega
  obtain ⟨c1, c2⟩ := U_bound (t := t) (by omega) (zn_chi n K x) (zn_chi n K (p x)) (zn_chi n K y)
    (zn_chi n K (p y)) (chi_mono h1.le) (chi_mono h2.le) (chi_mono h3.le)
  unfold val
  split_ifs with hc
  · exact c1 (chi_mono hc.le)
  · rw [chi_min, chi_rev hK hy]
    refine c2 (chi_mono (by omega)) fun h0 ⟨e1, e2, e3, e4⟩ => ?_
    rcases ht with ht | ⟨-, ht⟩
    · omega
    · unfold chi at e1 e2 e3 e4
      exact ht x y ⟨by omega, by omega, by omega, by omega, by omega, by omega, h1, h2, h3⟩

/-- Feature of an index. -/
def ft (f : ℤ → ℤ → ℤ) (n : ℕ) (p : ℕ → ℕ) (K i : ℕ) : ℤ := f (chi n K i) (chi n K (p i))

lemma pr_comm (n : ℕ) (f g : ℕ → ℤ) : pr n f g = pr n g f := by
  rw [pr_eq, pr_eq, mul_comm]; simp only [mul_comm (f _)]

lemma maj_le {n K : ℕ} {p : ℕ → ℕ} (hp : Invol n p) (hK : 2 * K < n) {t : ℤ}
    (ht : t = 1 ∨ (t = 0 ∧ ∀ z y, ¬ Wit n p K z y)) :
    2 * maj n p (chi n K) ≤ 2 * tot n (fun x => if x < p x then chi n K (p x) - chi n K x else 0) +
      (pr n (ft fF n p K) (ft fF n p K) + pr n (ft fC n p K) (ft fC n p K) +
        pr n (ft fH n p K) (ft fH n p K) + 2 * pr n (ft fC n p K) (ft fH n p K) +
        2 * pr n (ft (fG t) n p K) (ft fO n p K)) := by
  have ht' : t = 0 ∨ t = 1 := by omega
  let V : ℕ → ℕ → ℤ := fun x y => if Lnk p x y then val n p (chi n K) x y else 0
  let W : ℕ → ℕ → ℤ := fun x y => if x = y then 0 else
    U t (chi n K x) (chi n K (p x)) (chi n K y) (chi n K (p y))
  have hW : ∀ x ∈ range n, ∀ y ∈ range n, V x y + V y x ≤ W x y := by
    intro x hx y hy
    rw [mem_range] at hx hy
    have n1 : 0 ≤ W x y := by simp only [W]; split_ifs; exacts [le_rfl, U_nonneg ht']
    by_cases l1 : Lnk p x y
    · have l2 : ¬ Lnk p y x := fun l => by have := l.1; have := l1.1; omega
      have hxy : x ≠ y := l1.1.ne
      simp only [V, W, l1, l2, hxy, hxy.symm, ite_true, ite_false, add_zero]
      exact val_le hp hK ht hy l1
    by_cases l2 : Lnk p y x
    · have hxy : y ≠ x := l2.1.ne
      simp only [V, W, l1, l2, hxy, hxy.symm, ite_true, ite_false, zero_add]
      have := val_le hp hK ht hx l2
      unfold U at this ⊢; linarith
    · simp only [V, l1, l2, ite_false]; linarith
  have hs : 2 * ∑ x ∈ range n, ∑ y ∈ range n, V x y ≤ ∑ x ∈ range n, ∑ y ∈ range n, W x y := by
    have := sum_le_sum fun x hx => sum_le_sum fun y hy => hW x hx y hy
    simp only [sum_add_distrib] at this
    rw [sum_comm (f := fun x y => V y x)] at this
    linarith
  have e : ∑ x ∈ range n, ∑ y ∈ range n, W x y =
      (pr n (ft fF n p K) (ft fF n p K) + pr n (ft fC n p K) (ft fC n p K) +
        pr n (ft fH n p K) (ft fH n p K) + 2 * pr n (ft fC n p K) (ft fH n p K) +
        2 * pr n (ft (fG t) n p K) (ft fO n p K)) := by
    rw [show ∀ f g, 2 * pr n f g = pr n f g + pr n g f from fun f g => by rw [pr_comm n g f]; ring,
      show ∀ f g, 2 * pr n f g = pr n f g + pr n g f from fun f g => by rw [pr_comm n g f]; ring]
    simp only [pr, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [W, U, ft]; split_ifs <;> ring
  unfold maj tot
  dsimp only
  rw [sum_add_distrib, ← e]
  simp only [V] at hs
  linarith

lemma tot_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i = g i) : tot n f = tot n g :=
  sum_congr rfl fun i hi => h i (mem_range.1 hi)

lemma tot_add (n : ℕ) (f g : ℕ → ℤ) : tot n (fun i => f i + g i) = tot n f + tot n g :=
  sum_add_distrib

lemma tot_mul (n : ℕ) (c : ℤ) (f : ℕ → ℤ) : tot n (fun i => c * f i) = c * tot n f :=
  (mul_sum _ _ _).symm

lemma tot_nonneg {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ tot n f :=
  sum_nonneg fun i hi => h i (mem_range.1 hi)

lemma tot_le {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i ≤ g i) : tot n f ≤ tot n g :=
  sum_le_sum fun i hi => h i (mem_range.1 hi)

lemma tot_lt {n k : ℕ} (hk : k ≤ n) : tot n (fun i => ind (i < k)) = k := by
  unfold tot ind
  rw [sum_boole, ← card_range k]
  congr 2
  ext i; simp; omega

lemma tot_ge {n k : ℕ} (hk : k ≤ n) : tot n (fun i => ind (n - k ≤ i)) = k := by
  have : tot n (fun i => ind (i < n - k) + ind (n - k ≤ i)) = tot n (fun i => ind (i < n)) :=
    tot_congr fun i _ => by unfold ind; omega
  rw [tot_add, tot_lt (Nat.sub_le _ _), tot_lt le_rfl] at this
  omega

lemma tot_card {n k : ℕ} (hk : k ≤ n) (p : ℕ → ℕ) :
    tot n (fun i => ind (i < k ∧ k ≤ p i)) = ((range k).filter fun i => k ≤ p i).card := by
  unfold tot ind
  rw [sum_boole]
  congr 2
  ext i; simp; omega

lemma pr_self {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, f i * f i = f i) :
    pr n f f = tot n f * tot n f - tot n f := by rw [pr_eq, tot_congr h]

lemma pr_disj {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < n, f i * g i = 0) :
    pr n f g = tot n f * tot n g := by
  rw [pr_eq, tot_congr h]; simp [tot]

lemma arith {c d e h o t m : ℤ} (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hh : 0 ≤ h) (ho : 0 ≤ o)
    (hw : 1 ≤ d + e) (hhw : h ≤ d + e) (ht : t = 0 ∨ t = 1)
    (hm : 2 * m ≤ 2 * (2 * c + d + h) + ((c + d) * (c + d) - (c + d) + (c * c - c) + (h * h - h) +
      2 * (c * h) + 2 * ((t * (c + d) + (1 - t) * c) * o))) :
    0 ≤ (c + (d + e)) * (c + (d + e) - 1 + (d + h + o)) - m ∧
    (1 ≤ (c + (d + e)) * (c + (d + e) - 1 + (d + h + o)) - m ∨
      (d + e = 1 ∧ e * o = 0 ∧ (t = 0 → d * o = 0))) := by
  have k1 : 0 ≤ c * (d + e - 1) := mul_nonneg hc (by omega)
  have k2 : 0 ≤ d * (2 * (d + e) - 1 - d) := by
    rcases hd.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_nonneg hd (by omega)
  have k3 : 0 ≤ h * (2 * (d + e) - 1 - h) := by
    rcases hh.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · exact mul_nonneg hh (by omega)
  have k4 : 0 ≤ e * o := mul_nonneg he ho
  have k5 : 0 ≤ (d + e) * (d + e - 1) := mul_nonneg (by omega) (by omega)
  have k6 : 0 ≤ (1 - t) * (d * o) := mul_nonneg (by omega) (mul_nonneg hd ho)
  have key : 4 * (c * (d + e - 1)) + 2 * ((d + e) * (d + e - 1)) + d * (2 * (d + e) - 1 - d) +
      h * (2 * (d + e) - 1 - h) + 2 * (e * o) + 2 * ((1 - t) * (d * o)) ≤
      2 * ((c + (d + e)) * (c + (d + e) - 1 + (d + h + o)) - m) := by linarith
  refine ⟨by omega, ?_⟩
  by_cases hs : 1 ≤ (c + (d + e)) * (c + (d + e) - 1 + (d + h + o)) - m
  · exact Or.inl hs
  right
  refine ⟨?_, by omega, fun h0 => ?_⟩
  · by_contra hne
    have : 2 * 1 ≤ (d + e) * (d + e - 1) := mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  · subst h0; omega

/-- Abstract per-index identities in terms of zones. -/
structure ZF (a b : ℤ) : Prop where
  sF : fF a b * fF a b = fF a b
  sC : fC a b * fC a b = fC a b
  sH : fH a b * fH a b = fH a b
  dCH : fC a b * fH a b = 0
  dFO : fF a b * fO a b = 0
  dCO : fC a b * fO a b = 0
  nD : 0 ≤ fF a b - fC a b
  nE : 0 ≤ ind (a = -1) - fF a b
  nC : 0 ≤ fC a b
  nH : 0 ≤ fH a b
  nO : 0 ≤ fO a b
  mid : ind (a = 0) = (fF b a - fC b a) + fH a b + fO a b
  hi : fC b a + fH b a ≤ ind (a = 1)
  all : ind (a = -1) + ind (a = 1) + ind (a = 0) = 1
  up : a ≤ b → b - a = fF a b + fC a b + fH a b
  dn : b ≤ a → 0 = fF a b + fC a b + fH a b

lemma zone_facts {a b : ℤ} (h1 : Zn a) (h2 : Zn b) : ZF a b := by
  constructor <;> simp only [fF, fC, fH, fO, ind] <;>
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> norm_num

lemma idx_lo {n K i : ℕ} (hK : 2 * K < n) : ind (chi n K i = -1) = ind (i < K) := by
  unfold ind chi; omega
lemma idx_hi {n K i : ℕ} (hK : 2 * K < n) : ind (chi n K i = 1) = ind (n - K ≤ i) := by
  unfold ind chi; omega
lemma idx_j1 {n K i j : ℕ} (hK : 2 * K < n) : ind (i < K ∧ K ≤ j) = fF (chi n K i) (chi n K j) := by
  unfold fF ind chi; omega
lemma idx_j2 {n K i j : ℕ} (hK : 2 * K < n) :
    ind (i < n - K ∧ n - K ≤ j) = fC (chi n K i) (chi n K j) + fH (chi n K i) (chi n K j) := by
  unfold fC fH ind chi; omega
lemma idx_w {n K i j : ℕ} (hK : 2 * K < n) (hi : i < K) (hj : j < n - K) :
    ind (chi n K i = -1) - fC (chi n K i) (chi n K j) = 1 := by
  unfold fC ind chi; omega

lemma tot_sub (n : ℕ) (f g : ℕ → ℤ) : tot n (fun i => f i - g i) = tot n f - tot n g :=
  sum_sub_distrib _ _

lemma one_le_tot {n i : ℕ} {f : ℕ → ℤ} (hi : i < n) (h : ∀ j < n, 0 ≤ f j) (h1 : f i = 1) :
    1 ≤ tot n f := h1 ▸ single_le_sum (f := f) (fun j hj => h j (mem_range.1 hj)) (mem_range.2 hi)

lemma cases_aux {n r K nu c d e h o t j1 j2 : ℤ} (hn : n = 2 * r + 1) (h5 : 5 ≤ n) (hKn : K ≤ nu)
    (hnu : 2 * nu < n) (hd : 0 ≤ d) (he : 0 ≤ e) (hh : 0 ≤ h) (hhw : h ≤ d + e)
    (hm : d + h + o = n - 2 * K) (hj1 : j1 = c + d) (hj2 : j2 = c + h)
    (hrk : 2 * nu + 1 = n → j1 < nu ∧ j2 < nu) (w1 : d + e = 1) (eo : e * o = 0)
    (hdo : t = 0 → d * o = 0) (ht : t = 0 ∨ t = 1) (hK : K = c + (d + e)) : t = 1 := by
  have hr : K = r → j1 < r ∧ j2 < r := fun _ => by
    have := hrk (by omega); omega
  rcases (show d = 1 ∨ d = 0 by omega) with rfl | rfl
  · have : K < r := by
      by_contra hc
      have := hr (by omega); omega
    by_contra hc
    have := hdo (by omega); omega
  · obtain rfl : e = 1 := by omega
    have := hr (by omega); omega

lemma slack_aux {n nu K : ℕ} {p : ℕ → ℕ} (hA : Adm n nu p) (hodd : Odd n) (h5 : 5 ≤ n)
    (hK1 : 1 ≤ K) (hKn : K ≤ nu) {t : ℤ} (ht : t = 1 ∨ (t = 0 ∧ ∀ z y, ¬ Wit n p K z y)) :
    0 ≤ slack n p K ∧ (1 ≤ slack n p K ∨ t = 1) := by
  have hp := hA.invol
  have hnu := hA.le
  have hK : 2 * K < n := by omega
  obtain ⟨r, hr⟩ := hodd
  have zf := fun i => zone_facts (zn_chi n K i) (zn_chi n K (p i))
  have hm := maj_le hp hK ht
  have sw : ∀ f : ℤ → ℤ → ℤ, tot n (fun i => f (chi n K (p i)) (chi n K i)) = tot n (ft f n p K) := by
    intro f
    rw [← hp.tot_comp (ft f n p K)]
    exact tot_congr fun i hi => by simp only [ft, hp.inv i hi]
  have swD := sw (fun a b => fF a b - fC a b)
  have swC := sw fC
  have swH := sw fH
  rw [pr_self (f := ft fF n p K) fun i _ => (zf i).sF, pr_self (f := ft fC n p K) fun i _ => (zf i).sC,
    pr_self (f := ft fH n p K) fun i _ => (zf i).sH,
    pr_disj (f := ft fC n p K) (g := ft fH n p K) fun i _ => (zf i).dCH,
    pr_disj (f := ft (fG t) n p K) (g := ft fO n p K) fun i _ => by
      simp only [ft, fG]
      linear_combination t * (zf i).dFO + (1 - t) * (zf i).dCO] at hm
  have eG : tot n (ft (fG t) n p K) = t * tot n (ft fF n p K) + (1 - t) * tot n (ft fC n p K) := by
    rw [← tot_mul, ← tot_mul, ← tot_add]; rfl
  have earc : tot n (fun x => if x < p x then chi n K (p x) - chi n K x else 0) =
      tot n (ft fF n p K) + tot n (ft fC n p K) + tot n (ft fH n p K) := by
    rw [← tot_add, ← tot_add]
    refine tot_congr fun i _ => ?_
    split_ifs with h
    · exact (zf i).up (chi_mono h.le)
    · exact (zf i).dn (chi_mono (by omega))
  rw [eG, earc] at hm
  have eD : tot n (ft (fun a b => fF a b - fC a b) n p K) =
      tot n (ft fF n p K) - tot n (ft fC n p K) := tot_sub _ _ _
  have emid : tot n (ft (fun a b => fF a b - fC a b) n p K) + tot n (ft fH n p K) +
      tot n (ft fO n p K) = n - 2 * K := by
    have h1 := tot_congr (n := n) (f := fun i => ind (i < K) + ind (n - K ≤ i) + ind (chi n K i = 0))
      (g := fun i => ind (i < n)) fun i hi => by
        rw [← idx_lo hK, ← idx_hi hK, (zf i).all]; simp [ind, hi]
    have h2 : tot n (fun i => ind (chi n K i = 0)) = tot n (ft (fun a b => fF a b - fC a b) n p K) +
        tot n (ft fH n p K) + tot n (ft fO n p K) := by
      rw [← swD, ← tot_add, ← tot_add]
      exact tot_congr fun i _ => (zf i).mid
    rw [tot_add, tot_add, tot_lt (by omega), tot_ge (by omega), tot_lt le_rfl, h2] at h1
    linarith
  have ehi : tot n (ft fC n p K) + tot n (ft fH n p K) ≤ K := by
    have := tot_ge (n := n) (k := K) (by omega)
    rw [← this, ← swC, ← swH, ← tot_add]
    exact tot_le fun i _ => idx_hi hK ▸ (zf i).hi
  have elo : tot n (fun i => ind (i < K)) = K := tot_lt (by omega)
  have nD : 0 ≤ tot n (ft fF n p K) - tot n (ft fC n p K) := eD ▸ tot_nonneg fun i _ => (zf i).nD
  have nE : 0 ≤ (K : ℤ) - tot n (ft fF n p K) := by
    rw [← elo, ← tot_sub]; exact tot_nonneg fun i _ => idx_lo hK ▸ (zf i).nE
  have nw : 1 ≤ (K : ℤ) - tot n (ft fC n p K) := by
    obtain ⟨i, hi, hpi⟩ := hA.cut K hK1 hKn
    rw [← elo, ← tot_sub]
    refine one_le_tot (i := i) (by omega) (fun j _ => ?_) ?_
    · have := (zf j).nD; have := (zf j).nE
      rw [← idx_lo hK]; simp only [ft]; linarith
    · rw [← idx_lo hK]; exact idx_w hK hi hpi
  have j1 := tot_card (n := n) (k := K) (by omega) p
  have j2 := tot_card (n := n) (k := n - K) (by omega) p
  rw [tot_congr (g := ft fF n p K) fun i _ => idx_j1 hK] at j1
  rw [tot_congr (g := fun i => ft fC n p K i + ft fH n p K i) fun i _ => idx_j2 hK, tot_add] at j2
  have nC : 0 ≤ tot n (ft fC n p K) := tot_nonneg fun i _ => (zf i).nC
  have nH : 0 ≤ tot n (ft fH n p K) := tot_nonneg fun i _ => (zf i).nH
  have nO : 0 ≤ tot n (ft fO n p K) := tot_nonneg fun i _ => (zf i).nO
  rw [eD] at emid
  generalize tot n (ft fF n p K) = F at *
  generalize tot n (ft fC n p K) = c at *
  generalize tot n (ft fH n p K) = h at *
  generalize tot n (ft fO n p K) = o at *
  obtain ⟨d, rfl⟩ : ∃ d, F = c + d := ⟨F - c, by ring⟩
  obtain ⟨e, he⟩ : ∃ e, (K : ℤ) = c + (d + e) := ⟨K - (c + d), by ring⟩
  rw [add_sub_cancel_left] at nD emid
  have key := arith (c := c) (d := d) (e := e) (h := h) (o := o) (t := t)
    (m := maj n p (chi n K)) nC nD (by linarith) nH nO (by linarith) (by linarith)
    (by rcases ht with h | h; exacts [Or.inr h, Or.inl h.1]) (by linarith)
  have es : (c + (d + e)) * (c + (d + e) - 1 + (d + h + o)) - maj n p (chi n K) = slack n p K := by
    rw [emid, ← he]; unfold slack; ring
  rw [es] at key
  refine key.imp_right (Or.imp_right fun ⟨w1, eo, hdo⟩ => ?_)
  exact cases_aux (n := n) (r := r) (nu := nu) (by omega) (by omega) (by omega) (by omega) nD
    (by linarith) nH (by linarith) emid j1.symm j2.symm
    (fun h' => ⟨by exact_mod_cast hA.rank (by omega) K (by omega),
      by exact_mod_cast hA.rank (by omega) (n - K) (by omega)⟩) w1 eo hdo
    (by rcases ht with h | h; exacts [Or.inr h, Or.inl h.1]) he

/-- Each layer has positive slack, or has slack zero and a witness. -/
theorem slack_cases {n nu K : ℕ} {p : ℕ → ℕ} (hA : Adm n nu p) (hodd : Odd n) (h5 : 5 ≤ n)
    (hK1 : 1 ≤ K) (hKn : K ≤ nu) : 1 ≤ slack n p K ∨ (0 ≤ slack n p K ∧ ∃ z y, Wit n p K z y) := by
  by_cases hw : ∃ z y, Wit n p K z y
  · exact Or.inr ⟨(slack_aux hA hodd h5 hK1 hKn (Or.inl rfl)).1, hw⟩
  · obtain ⟨-, h⟩ := slack_aux hA hodd h5 hK1 hKn (Or.inr ⟨rfl, fun z y h => hw ⟨z, y, h⟩⟩)
    exact Or.inl (h.resolve_right (by omega))

end CountPart.Cusp
