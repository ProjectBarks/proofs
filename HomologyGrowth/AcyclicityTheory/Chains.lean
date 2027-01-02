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

@[expose] public section

/-!
# Augmented simplicial chains

Chains are finite integer combinations of finite sets of vertices. A simplicial complex is a
predicate on finite sets, closed under subsets and containing `∅`. `Acyc K k` says that every
cycle supported on simplices with `n < k` vertices bounds; this is `(k-2)`-acyclicity in the
usual indexing by dimension.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.openClassical false
set_option linter.unusedSimpArgs false

namespace AcyclicityTheory

noncomputable section
open Classical Finsupp

/-- A tournament on the vertices, used to orient simplices. -/
class Orient (α : Type*) where
  lt : α → α → Prop
  irrefl : ∀ x, ¬ lt x x
  tri : ∀ x y, x ≠ y → (lt x y ↔ ¬ lt y x)

/-- The orientation extending a strict partial order. -/
@[instance_reducible] def Orient.ofLT (α : Type*) [PartialOrder α] : Orient α where
  lt x y := x < y ∨ (¬ y < x ∧ WellOrderingRel x y)
  irrefl x := by simp [irrefl_of (WellOrderingRel (α := α)) x]
  tri x y h := by
    have h1 : WellOrderingRel x y ∨ WellOrderingRel y x := trichotomous_of WellOrderingRel x y |>.elim Or.inl (fun h' => h'.elim (fun e => absurd e h) Or.inr)
    have h2 : WellOrderingRel x y → ¬ WellOrderingRel y x := fun a b => asymm a b
    have h3 : x < y → ¬ y < x := fun a b => lt_asymm a b
    tauto

theorem Orient.ofLT_lt {α : Type*} [PartialOrder α] {x y : α} (h : x < y) : (Orient.ofLT α).lt x y := Or.inl h

abbrev Ch (α : Type*) := Finset α →₀ ℤ

variable {α : Type*}

/-- Linear extension of a map on simplices. -/
def lin (f : Finset α → Ch α) : Ch α →ₗ[ℤ] Ch α := Finsupp.linearCombination ℤ f

@[simp] theorem lin_single (f : Finset α → Ch α) (s : Finset α) (a : ℤ) :
    lin f (single s a) = a • f s := by simp [lin]

/-- `c` is supported on simplices satisfying `P`. -/
def Supp (P : Finset α → Prop) (c : Ch α) : Prop := ∀ s ∈ c.support, P s

namespace Supp
variable {P Q : Finset α → Prop} {c d : Ch α}

theorem zero : Supp P (0 : Ch α) := by simp [Supp]
theorem add (h : Supp P c) (h' : Supp P d) : Supp P (c + d) := fun s hs =>
  (Finset.mem_union.1 (Finsupp.support_add hs)).elim (h s) (h' s)
theorem neg (h : Supp P c) : Supp P (-c) := by simpa [Supp] using h
theorem sub (h : Supp P c) (h' : Supp P d) : Supp P (c - d) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : Supp P c) (a : ℤ) : Supp P (a • c) := fun s hs => h s (Finsupp.support_smul hs)
theorem mono (h : Supp P c) (hPQ : ∀ s, P s → Q s) : Supp Q c := fun s hs => hPQ s (h s hs)
theorem and (h : Supp P c) (h' : Supp Q c) : Supp (fun s => P s ∧ Q s) c := fun s hs => ⟨h s hs, h' s hs⟩
theorem single {s : Finset α} (h : P s) (a : ℤ) : Supp P (Finsupp.single s a) := fun t ht => by
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ht)]; exact h
theorem sum {ι : Type*} (t : Finset ι) (f : ι → Ch α) (h : ∀ i ∈ t, Supp P (f i)) :
    Supp P (∑ i ∈ t, f i) :=
  Finset.sum_induction f (Supp P) (fun _ _ => add) zero h
theorem map (h : Supp P c) (f : Finset α → Ch α) (hf : ∀ s, P s → Supp Q (f s)) : Supp Q (lin f c) := by
  unfold lin; rw [Finsupp.linearCombination_apply]
  exact sum _ _ fun s hs => (hf s (h s hs)).smul _
theorem ind {motive : Ch α → Prop} (h : Supp P c) (h0 : motive 0)
    (hadd : ∀ c d, motive c → motive d → motive (c + d))
    (hs : ∀ s a, P s → motive (Finsupp.single s a)) : motive c := by
  rw [← Finsupp.sum_single c]
  exact Finset.sum_induction _ motive hadd h0 fun s hs' => hs s _ (h s hs')
end Supp

theorem ch_ind {motive : Ch α → Prop} (c : Ch α) (h0 : motive 0)
    (hadd : ∀ c d, motive c → motive d → motive (c + d))
    (hs : ∀ s a, motive (Finsupp.single s a)) : motive c :=
  Supp.ind (P := fun _ => True) (fun _ _ => trivial) h0 hadd fun s a _ => hs s a

/-- Restriction of a chain to the simplices satisfying `P`. -/
def res (P : Finset α → Prop) : Ch α →ₗ[ℤ] Ch α := lin fun s => if P s then single s 1 else 0

theorem res_apply (P : Finset α → Prop) (c : Ch α) (s : Finset α) :
    res P c s = if P s then c s else 0 := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; split_ifs <;> simp
  | hs t a =>
    by_cases h : P t <;> by_cases e : t = s
    · subst e; simp [res, h]
    · simp [res, h, e]
    · subst e; simp [res, h]
    · simp [res, h, e]

theorem supp_res (P : Finset α → Prop) (c : Ch α) : Supp P (res P c) := fun s hs => by
  rw [Finsupp.mem_support_iff, res_apply] at hs; by_contra h; simp [h] at hs

theorem Supp.res {P Q : Finset α → Prop} {c : Ch α} (h : Supp Q c) : Supp Q (AcyclicityTheory.res P c) := fun s hs => by
  apply h; rw [Finsupp.mem_support_iff, res_apply] at hs; rw [Finsupp.mem_support_iff]
  split_ifs at hs <;> simp_all

theorem Supp.res_eq {P : Finset α → Prop} {c : Ch α} (h : Supp P c) : AcyclicityTheory.res P c = c := by
  ext s; rw [res_apply]; split_ifs with hs
  · rfl
  · exact (Finsupp.notMem_support_iff.1 fun h' => hs (h s h')).symm

theorem res_add_res_not (P : Finset α → Prop) (c : Ch α) : res P c + res (fun s => ¬ P s) c = c := by
  ext s; simp only [Finsupp.add_apply, res_apply]; split_ifs <;> simp_all

section Oriented
variable [O : Orient α]

/-- Sign of the vertex `x` in the simplex `s`. -/
def sgn (s : Finset α) (x : α) : ℤ := (-1) ^ (s.filter fun y => O.lt y x).card

theorem sgn_mul_self (s : Finset α) (x : α) : sgn s x * sgn s x = 1 := by
  unfold sgn; rw [← mul_pow]; simp

theorem sgn_insert_self (s : Finset α) (x : α) : sgn (insert x s) x = sgn s x := by
  unfold sgn; rw [Finset.filter_insert]; simp [O.irrefl x]

theorem sgn_erase (s : Finset α) (x : α) : sgn (s.erase x) x = sgn s x := by
  unfold sgn; rw [Finset.filter_erase, Finset.erase_eq_of_notMem]; simp [O.irrefl x]

theorem sgn_insert (s : Finset α) {x y : α} (hy : y ∉ s) :
    sgn (insert y s) x = if O.lt y x then - sgn s x else sgn s x := by
  unfold sgn; rw [Finset.filter_insert]; split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [hy]), pow_succ]; ring
  · rfl

theorem sgn_swap {s : Finset α} {x y : α} (hx : x ∉ s) (hy : y ∉ s) (hxy : x ≠ y) :
    sgn (insert y s) x * sgn s y = - (sgn (insert x s) y * sgn s x) := by
  rw [sgn_insert s hy, sgn_insert s hx]
  have := O.tri x y hxy
  by_cases h : O.lt x y
  · have h' := this.1 h; simp [h, h']; ring
  · have h' : O.lt y x := by tauto
    simp [h, h']; ring

/-- Boundary of one simplex. -/
def bd1 (s : Finset α) : Ch α := ∑ x ∈ s, single (s.erase x) (sgn s x)

/-- The augmented boundary. -/
def bd : Ch α →ₗ[ℤ] Ch α := lin bd1

/-- Coning off to `v`. -/
def cone (v : α) : Ch α →ₗ[ℤ] Ch α := lin fun s => if v ∈ s then 0 else single (insert v s) (sgn s v)

/-- Removing `v`, with sign. -/
def del (v : α) : Ch α →ₗ[ℤ] Ch α := lin fun s => if v ∈ s then single (s.erase v) (sgn s v) else 0

@[simp] theorem bd_single (s : Finset α) (a : ℤ) : bd (single s a) = a • bd1 s := lin_single _ _ _

theorem bd1_insert {s : Finset α} {v : α} (hv : v ∉ s) :
    bd1 (insert v s) = single s (sgn s v) + ∑ x ∈ s, single (insert v (s.erase x)) (sgn (insert v s) x) := by
  unfold bd1; rw [Finset.sum_insert hv, Finset.erase_insert hv, sgn_insert_self]
  congr 1; refine Finset.sum_congr rfl fun x hx => ?_
  have : v ≠ x := fun e => hv (e ▸ hx)
  rw [Finset.erase_insert_of_ne this]

theorem cone_single (v : α) (s : Finset α) (a : ℤ) :
    cone v (single s a) = if v ∈ s then 0 else single (insert v s) (a * sgn s v) := by
  unfold cone; rw [lin_single]; split_ifs <;> simp

theorem del_single (v : α) (s : Finset α) (a : ℤ) :
    del v (single s a) = if v ∈ s then single (s.erase v) (a * sgn s v) else 0 := by
  unfold del; rw [lin_single]; split_ifs <;> simp

theorem bd_cone_one {s : Finset α} {v : α} (hv : v ∉ s) :
    bd (cone v (single s 1)) + cone v (bd (single s 1)) = single s 1 := by
  rw [cone_single, ite_eq_right hv, bd_single, bd1_insert hv, bd_single, one_smul]
  unfold bd1; rw [map_sum, smul_add, smul_single, smul_eq_mul, one_mul, sgn_mul_self, add_assoc,
    Finset.smul_sum, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro x hx
  have hxv : x ≠ v := fun e => hv (e ▸ hx)
  have hv' : v ∉ s.erase x := fun h => hv (Finset.mem_of_mem_erase h)
  have hx' : x ∉ s.erase x := Finset.notMem_erase x s
  rw [cone_single, ite_eq_right hv', smul_single, smul_eq_mul, ← single_add]
  have := sgn_swap hx' hv' hxv
  have e1 : sgn (insert v (s.erase x)) x = sgn (insert v s) x := by
    rw [← sgn_erase (insert v s) x, Finset.erase_insert_of_ne hxv.symm]
  rw [Finset.insert_erase hx, sgn_erase, e1] at this
  have e3 : sgn s v * sgn (insert v s) x + sgn s x * sgn (s.erase x) v =
      (sgn (insert v s) x * sgn (s.erase x) v + sgn s v * sgn s x) * (sgn s v * sgn (s.erase x) v) := by
    linear_combination (-(sgn s v * sgn (insert v s) x)) * sgn_mul_self (s.erase x) v
      - (sgn s x * sgn (s.erase x) v) * sgn_mul_self s v
  rw [e3, this]; simp

theorem bd_cone (v : α) (c : Ch α) : bd (cone v c) + cone v (bd c) = c := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hc, hd]
  | hs s a =>
    have e : (single s a : Ch α) = a • single s 1 := by simp
    rw [e, map_smul, map_smul, map_smul, map_smul, ← smul_add]; congr 1
    by_cases hv : v ∈ s
    · obtain ⟨t, ht, rfl⟩ : ∃ t, v ∉ t ∧ s = insert v t := ⟨_, Finset.notMem_erase v s, (Finset.insert_erase hv).symm⟩
      rw [cone_single, ite_eq_left hv, map_zero, zero_add, bd_single, one_smul, bd1_insert ht, map_add,
        cone_single, ite_eq_right ht, sgn_mul_self, map_sum, Finset.sum_eq_zero, add_zero]
      intro x _; rw [cone_single, ite_eq_left (Finset.mem_insert_self _ _)]
    · exact bd_cone_one hv

theorem bd_bd1 (s : Finset α) : bd (bd1 s) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [bd1]
  | insert v t hv ih =>
    have h := bd_cone_one hv
    have e : (single (insert v t) (1 : ℤ)) = sgn t v • cone v (single t 1) := by
      rw [cone_single, ite_eq_right hv, smul_single, smul_eq_mul, one_mul, sgn_mul_self]
    have e2 : bd1 (insert v t) = bd (single (insert v t) 1) := by simp
    rw [e2, e, map_smul, map_smul, eq_sub_of_add_eq h, map_sub, eq_sub_of_add_eq (bd_cone v _),
      bd_single, one_smul, ih]
    simp

theorem bd_bd (c : Ch α) : bd (bd c) = 0 := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp [hc, hd]
  | hs s a => simp [bd_bd1]

theorem cone_del (v : α) (c : Ch α) : cone v (del v c) = res (fun s => v ∈ s) c := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp [hc, hd]
  | hs s a =>
    rw [del_single]; unfold res; rw [lin_single]
    split_ifs with hv
    · rw [cone_single, ite_eq_right (Finset.notMem_erase v s), sgn_erase, mul_assoc, sgn_mul_self,
        mul_one, Finset.insert_erase hv]; simp
    · simp

theorem del_cone (v : α) (c : Ch α) : del v (cone v c) = res (fun s => v ∉ s) c := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp [hc, hd]
  | hs s a =>
    rw [cone_single]; unfold res; rw [lin_single]
    by_cases hv : v ∈ s
    · simp [hv]
    · rw [ite_eq_right hv, ite_eq_left hv, del_single, ite_eq_left (Finset.mem_insert_self _ _),
        Finset.erase_insert hv, sgn_insert_self, mul_assoc, sgn_mul_self]; simp

theorem del_of_supp {v : α} {c : Ch α} (h : Supp (fun s => v ∉ s) c) : del v c = 0 := by
  refine h.ind (motive := fun c => del v c = 0) (by simp) (fun c d hc hd => by simp [hc, hd]) ?_
  intro s a hs; rw [del_single, ite_eq_right hs]

theorem supp_del (v : α) (c : Ch α) : Supp (fun s => v ∉ s) (del v c) :=
  Supp.map (P := fun _ => True) (fun _ _ => trivial) _ fun s _ => by
    split_ifs
    · exact Supp.single (Finset.notMem_erase v s) _
    · exact Supp.zero

theorem supp_cone (v : α) (c : Ch α) : Supp (fun s => v ∈ s) (cone v c) :=
  Supp.map (P := fun _ => True) (fun _ _ => trivial) _ fun s _ => by
    split_ifs
    · exact Supp.zero
    · exact Supp.single (Finset.mem_insert_self v s) _

theorem Supp.del {P Q : Finset α → Prop} {c : Ch α} (v : α) (h : Supp P c)
    (hPQ : ∀ s, v ∉ s → P (insert v s) → Q s) : Supp Q (AcyclicityTheory.del v c) :=
  h.map _ fun s hs => by
    split_ifs with hv
    · exact Supp.single (hPQ _ (Finset.notMem_erase v s) (by rwa [Finset.insert_erase hv])) _
    · exact Supp.zero

theorem Supp.cone {P Q : Finset α → Prop} {c : Ch α} (v : α) (h : Supp P c)
    (hPQ : ∀ s, P s → v ∉ s → Q (insert v s)) : Supp Q (AcyclicityTheory.cone v c) :=
  h.map _ fun s hs => by
    split_ifs with hv
    · exact Supp.zero
    · exact Supp.single (hPQ _ hs hv) _

theorem Supp.bd {P Q : Finset α → Prop} {c : Ch α} (h : Supp P c)
    (hPQ : ∀ s, P s → ∀ x ∈ s, Q (s.erase x)) : Supp Q (AcyclicityTheory.bd c) :=
  h.map _ fun s hs => Supp.sum _ _ fun x hx => Supp.single (hPQ s hs x hx) _

theorem del_bd (v : α) (c : Ch α) : del v (bd c) = - bd (del v c) := by
  have hc := res_add_res_not (fun s => v ∈ s) c
  have h1 : del v (bd (res (fun s => ¬ v ∈ s) c)) = 0 :=
    del_of_supp ((supp_res _ c).bd fun s hs x _ h => hs (Finset.mem_of_mem_erase h))
  have h2 := bd_cone v (del v c)
  rw [cone_del] at h2
  conv_lhs => rw [← hc]
  rw [map_add, map_add, h1, add_zero, eq_sub_of_add_eq h2, map_sub, del_of_supp (supp_del v c),
    del_cone, Supp.res_eq (P := fun s => v ∉ s) (c := bd (del v c))
      ((supp_del v c).bd fun s hs x _ h => hs (Finset.mem_of_mem_erase h)), zero_sub]

/-- `K` is a simplicial complex containing the empty simplex. -/
structure IsCplx (K : Finset α → Prop) : Prop where
  empty : K ∅
  sub : ∀ s t, K s → t ⊆ s → K t

/-- Chains of simplices of `K` with `n` vertices. -/
def IsCh (K : Finset α → Prop) (n : ℕ) (c : Ch α) : Prop := Supp (fun s => K s ∧ s.card = n) c

/-- Every cycle on simplices with fewer than `k` vertices is a boundary. -/
def Acyc (K : Finset α → Prop) (k : ℕ) : Prop :=
  ∀ n < k, ∀ c, IsCh K n c → bd c = 0 → ∃ e, IsCh K (n + 1) e ∧ bd e = c

def link (K : Finset α → Prop) (v : α) (s : Finset α) : Prop := v ∉ s ∧ K (insert v s)

def without (K : Finset α → Prop) (X : α → Prop) (s : Finset α) : Prop := K s ∧ ∀ x ∈ s, ¬ X x

theorem IsCplx.link {K : Finset α → Prop} (hK : IsCplx K) {v : α} (hv : K {v}) : IsCplx (link K v) :=
  ⟨⟨by simp, by simpa using hv⟩, fun s t hs hts => ⟨fun h => hs.1 (hts h), hK.sub _ _ hs.2 (Finset.insert_subset_insert v hts)⟩⟩

theorem IsCplx.without {K : Finset α → Prop} (hK : IsCplx K) (X : α → Prop) : IsCplx (without K X) :=
  ⟨⟨hK.empty, by simp⟩, fun s t hs hts => ⟨hK.sub _ _ hs.1 hts, fun x hx => hs.2 x (hts hx)⟩⟩

theorem acyc_zero (K : Finset α → Prop) : Acyc K 0 := fun n h => absurd h (Nat.not_lt_zero n)

theorem Acyc.mono {K : Finset α → Prop} {k l : ℕ} (h : Acyc K k) (hl : l ≤ k) : Acyc K l :=
  fun n hn => h n (lt_of_lt_of_le hn hl)

theorem IsCh.bd {K : Finset α → Prop} (hK : IsCplx K) {n : ℕ} {c : Ch α} (h : IsCh K (n + 1) c) :
    IsCh K n (AcyclicityTheory.bd c) :=
  Supp.bd h fun s hs x hx => ⟨hK.sub _ _ hs.1 (Finset.erase_subset _ _), by
    rw [Finset.card_erase_of_mem hx, hs.2]; rfl⟩

theorem IsCh.cone {K L : Finset α → Prop} {v : α} {n : ℕ} {c : Ch α} (h : IsCh L n c)
    (hL : ∀ s, L s → v ∉ s → K (insert v s)) : IsCh K (n + 1) (AcyclicityTheory.cone v c) :=
  Supp.cone v h fun s hs hv => ⟨hL s hs.1 hv, by rw [Finset.card_insert_of_notMem hv, hs.2]⟩

theorem IsCh.del {K : Finset α → Prop} (v : α) {n : ℕ} {c : Ch α} (h : IsCh K (n + 1) c) :
    IsCh (link K v) n (AcyclicityTheory.del v c) :=
  Supp.del v h fun s hv hs => ⟨⟨hv, hs.1⟩, by
    have := hs.2; rw [Finset.card_insert_of_notMem hv] at this; omega⟩

theorem del_eq_zero_of_card_zero {K : Finset α → Prop} (v : α) {c : Ch α} (h : IsCh K 0 c) :
    del v c = 0 :=
  del_of_supp (Supp.mono h fun s hs hv => by
    have := Finset.card_pos.2 ⟨v, hv⟩; omega)

theorem acyc_cone {K : Finset α → Prop} (v : α) (hK : ∀ s, K s → K (insert v s)) (k : ℕ) :
    Acyc K k := fun n _ c hc h0 =>
  ⟨cone v c, hc.cone fun s hs _ => hK s hs, by simpa [h0] using bd_cone v c⟩

/-- Remove the simplices through `v` from `c`, changing `c` by a boundary. The new simplices
lie in the link of `v`. -/
theorem clear_vertex {K : Finset α → Prop} {M : Finset α → Prop} (hK : IsCplx K) (v : α) {n k : ℕ}
    (hL : Acyc (link K v) k) (hn : n ≤ k) {c : Ch α} (hc : IsCh K n c) (hM : Supp M c)
    (hML : ∀ s, link K v s → M s) (hd : del v (bd c) = 0) :
    ∃ c', IsCh (without K (· = v)) n c' ∧ Supp M c' ∧ bd c' = bd c ∧ ∃ e, IsCh K (n + 1) e ∧ bd e = c' - c := by
  have fin : ∀ e, IsCh K (n + 1) e → Supp (fun s => link K v s ∨ v ∈ s) (bd e) → del v (c + bd e) = 0 →
      ∃ c', IsCh (without K (· = v)) n c' ∧ Supp M c' ∧ bd c' = bd c ∧ ∃ e, IsCh K (n + 1) e ∧ bd e = c' - c := by
    intro e he heM h0
    have h1 : IsCh K n (c + bd e) := Supp.add hc (he.bd hK)
    have h2 := res_add_res_not (fun s => v ∈ s) (c + bd e)
    rw [← cone_del, h0, map_zero, zero_add] at h2
    refine ⟨c + bd e, ?_, ?_, by simp [bd_bd], e, he, by simp⟩
    · rw [← h2]
      exact ((supp_res _ _).and h1.res).mono fun s hs => ⟨⟨hs.2.1, fun x hx e => hs.1 (e ▸ hx)⟩, hs.2.2⟩
    · rw [← h2, map_add]
      exact hM.res.add (((supp_res _ _).and heM.res).mono fun s hs => hML s (hs.2.resolve_right hs.1))
  cases n with
  | zero => exact fin 0 Supp.zero (by simpa using Supp.zero) (by simpa using del_eq_zero_of_card_zero v hc)
  | succ n =>
    obtain ⟨e, he, hbe⟩ := hL n (by omega) _ (hc.del v) (by rw [del_bd] at hd; simpa using hd)
    refine fin (cone v e) (he.cone fun s hs _ => hs.2) ?_ ?_
    · rw [eq_sub_of_add_eq (bd_cone v e)]
      exact (Supp.mono he fun s hs => Or.inl hs.1).sub ((supp_cone v _).mono fun s hs => Or.inr hs)
    · rw [map_add, del_bd, del_cone, Supp.res_eq (Supp.mono he fun s hs => hs.1.1), hbe, add_neg_cancel]

theorem acyc_attach_one {K : Finset α → Prop} (hK : IsCplx K) (v : α) {k : ℕ}
    (h0 : Acyc (without K (· = v)) k) (hL : Acyc (link K v) (k - 1)) : Acyc K k := by
  intro n hn c hc hd
  obtain ⟨c', hc', -, hbc, e, he, hbe⟩ := clear_vertex (M := fun _ => True) hK v hL (by omega) hc
    (fun _ _ => trivial) (fun _ _ => trivial) (by simp [hd])
  obtain ⟨f, hf, hbf⟩ := h0 n hn _ hc' (hbc.trans hd)
  exact ⟨f - e, Supp.sub (Supp.mono hf fun s hs => ⟨hs.1.1, hs.2⟩) he, by simp [hbf, hbe]⟩

theorem acyc_remove_one {K : Finset α → Prop} (hK : IsCplx K) (v : α) {k : ℕ}
    (h : Acyc K (k + 1)) (hL : Acyc (link K v) k) : Acyc (without K (· = v)) k := by
  intro n hn c hc hd
  obtain ⟨f, hf, hbf⟩ := h n (by omega) c (Supp.mono hc fun s hs => ⟨hs.1.1, hs.2⟩) hd
  have : del v (bd f) = 0 := by
    rw [hbf]; exact del_of_supp (Supp.mono hc fun s hs hv => hs.1.2 v hv rfl)
  obtain ⟨f', hf', -, hbf', -⟩ := clear_vertex (M := fun _ => True) hK v hL (by omega) hf
    (fun _ _ => trivial) (fun _ _ => trivial) this
  exact ⟨_, hf', hbf'.trans hbf⟩

end Oriented
end
end AcyclicityTheory
