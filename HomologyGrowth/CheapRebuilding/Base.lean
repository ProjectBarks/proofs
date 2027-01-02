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
# Based free abelian groups and graded total complexes

A based free abelian group is `B →₀ ℤ`. A complex is one such group with a degree function on
`B` and an endomorphism lowering degree by one.
-/

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace CheapRebuilding

noncomputable section
open Classical Finsupp

abbrev Ch (B : Type*) := B →₀ ℤ
abbrev Mp (B C : Type*) := Ch B →ₗ[ℤ] Ch C

variable {B C D E : Type*}

/-- The basis element `b`. -/
abbrev bs (b : B) : Ch B := single b 1

/-- Linear extension. -/
def lin {M : Type*} [AddCommGroup M] (f : B → M) : Ch B →ₗ[ℤ] M :=
  Finsupp.linearCombination ℤ f

@[simp] theorem lin_single {M : Type*} [AddCommGroup M] (f : B → M) (b : B) (a : ℤ) :
    lin f (single b a) = a • f b := by simp [lin]

theorem lin_apply {M : Type*} [AddCommGroup M] (f : B → M) (c : Ch B) :
    lin f c = ∑ b ∈ c.support, c b • f b := rfl

theorem map_eq_sum {M : Type*} [AddCommGroup M] (f : Ch B →ₗ[ℤ] M) (c : Ch B) :
    f c = ∑ b ∈ c.support, c b • f (bs b) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_smul]; simp

theorem ch_ind {p : Ch B → Prop} (c : Ch B) (h0 : p 0) (hadd : ∀ c d, p c → p d → p (c + d))
    (hs : ∀ b (a : ℤ), p (a • bs b)) : p c := by
  rw [← Finsupp.sum_single c]
  refine Finset.sum_induction _ p hadd h0 fun b _ => ?_
  simpa using hs b (c b)

theorem mp_ext {M : Type*} [AddCommGroup M] {f g : Ch B →ₗ[ℤ] M}
    (h : ∀ b, f (bs b) = g (bs b)) : f = g :=
  Finsupp.lhom_ext' fun b => LinearMap.ext_ring (h b)

/-- `c` is supported on `p`. -/
def Supp (p : B → Prop) (c : Ch B) : Prop := ∀ b, c b ≠ 0 → p b

namespace Supp
variable {p q : B → Prop} {c d : Ch B}

theorem zero : Supp p (0 : Ch B) := by simp [Supp]
theorem add (h : Supp p c) (h' : Supp p d) : Supp p (c + d) := fun b hb => by
  by_cases hc : c b = 0
  · exact h' b (by simpa [hc] using hb)
  · exact h b hc
theorem neg (h : Supp p c) : Supp p (-c) := fun b hb => h b (by simpa using hb)
theorem sub (h : Supp p c) (h' : Supp p d) : Supp p (c - d) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : Supp p c) (a : ℤ) : Supp p (a • c) := fun b hb => h b fun e => hb (by simp [e])
theorem mono (h : Supp p c) (hpq : ∀ b, p b → q b) : Supp q c := fun b hb => hpq b (h b hb)
theorem and (h : Supp p c) (h' : Supp q c) : Supp (fun b => p b ∧ q b) c :=
  fun b hb => ⟨h b hb, h' b hb⟩
theorem single {b : B} (h : p b) (a : ℤ) : Supp p (Finsupp.single b a) := fun b' hb' => by
  rw [Finsupp.single_apply] at hb'; split_ifs at hb' with e
  · exact e ▸ h
  · exact absurd rfl hb'
theorem sum {ι : Type*} (t : Finset ι) (f : ι → Ch B) (h : ∀ i ∈ t, Supp p (f i)) :
    Supp p (∑ i ∈ t, f i) := Finset.sum_induction f (Supp p) (fun _ _ => add) zero h
theorem mem (h : Supp p c) {b : B} (hb : b ∈ c.support) : p b := h b (Finsupp.mem_support_iff.1 hb)
theorem map {q : C → Prop} (h : Supp p c) (f : Mp B C) (hf : ∀ b, p b → Supp q (f (bs b))) :
    Supp q (f c) := by
  rw [map_eq_sum]; exact sum _ _ fun b hb => (hf b (h.mem hb)).smul _
theorem eq_zero (h : Supp p c) (hp : ∀ b, ¬ p b) : c = 0 := by
  ext b; by_contra hb; exact hp b (h b hb)
/-- Two maps agreeing on `p` agree on chains supported on `p`. -/
theorem congr {M : Type*} [AddCommGroup M] (h : Supp p c) (f g : Ch B →ₗ[ℤ] M)
    (hfg : ∀ b, p b → f (bs b) = g (bs b)) : f c = g c := by
  rw [map_eq_sum f, map_eq_sum g]
  exact Finset.sum_congr rfl fun b hb => by rw [hfg b (h.mem hb)]
theorem ind {motive : Ch B → Prop} (h : Supp p c) (h0 : motive 0)
    (hadd : ∀ c d, motive c → motive d → motive (c + d))
    (hs : ∀ b (a : ℤ), p b → motive (a • bs b)) : motive c := by
  have := map_eq_sum (LinearMap.id : Mp B B) c
  rw [LinearMap.id_apply] at this
  rw [this]
  exact Finset.sum_induction _ motive hadd h0 fun b hb => hs b _ (h.mem hb)
end Supp

/-- Projection onto the span of `p`. -/
def pr (p : B → Prop) : Mp B B := lin fun b => if p b then bs b else 0

theorem pr_apply (p : B → Prop) (c : Ch B) (b : B) : pr p c b = if p b then c b else 0 := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; split_ifs <;> simp
  | hs b' a =>
    rw [map_smul, pr, lin_single, one_smul]
    by_cases e : b' = b
    · subst e; split_ifs <;> simp
    · split_ifs <;> simp [e]

theorem supp_pr (p : B → Prop) (c : Ch B) : Supp p (pr p c) := fun b hb => by
  rw [pr_apply] at hb; split_ifs at hb with h
  · exact h
  · exact absurd rfl hb

theorem Supp.restrict {p q : B → Prop} {c : Ch B} (h : Supp q c) : Supp q (pr p c) := fun b hb => by
  rw [pr_apply] at hb; split_ifs at hb
  · exact h b hb
  · exact absurd rfl hb

theorem Supp.pr_eq {p : B → Prop} {c : Ch B} (h : Supp p c) : pr p c = c := by
  ext b; rw [pr_apply]; split_ifs with hp
  · rfl
  · by_contra hne; exact hp (h b (Ne.symm hne))

theorem pr_bs (p : B → Prop) (b : B) : pr p (bs b) = if p b then bs b else 0 := by
  simp [pr]

theorem pr_pr (p q : B → Prop) (c : Ch B) : pr p (pr q c) = pr (fun b => p b ∧ q b) c := by
  ext b; simp only [pr_apply]; by_cases hp : p b <;> by_cases hq : q b <;> simp [hp, hq]

theorem pr_congr {p q : B → Prop} (h : ∀ b, p b ↔ q b) (c : Ch B) : pr p c = pr q c := by
  rw [show p = q from funext fun b => propext (h b)]

/-! ### Grading -/

/-- `f` sends each basis element `b` into the span of `{c | r (deg b) (deg' c)}`. -/
def Gr (deg : B → ℕ) (deg' : C → ℕ) (r : ℕ → ℕ → Prop) (f : Mp B C) : Prop :=
  ∀ b, Supp (fun c => r (deg b) (deg' c)) (f (bs b))

/-- Homogeneous of shift `s`: `deg' c + t = deg b + s`. -/
def Sh (deg : B → ℕ) (deg' : C → ℕ) (s t : ℕ) (f : Mp B C) : Prop :=
  Gr deg deg' (fun i j => j + t = i + s) f

theorem Gr.supp {deg : B → ℕ} {deg' : C → ℕ} {r : ℕ → ℕ → Prop} {f : Mp B C}
    (hf : Gr deg deg' r f) {p q : ℕ → Prop} {c : Ch B} (hc : Supp (fun b => p (deg b)) c)
    (hpq : ∀ i j, p i → r i j → q j) : Supp (fun c => q (deg' c)) (f c) :=
  hc.map f fun b hb => (hf b).mono fun _ h => hpq _ _ hb h

theorem Sh.homog {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f : Mp B C} (hf : Sh deg deg' s t f)
    {i j : ℕ} {c : Ch B} (hc : Supp (fun b => deg b = i) c) (hij : j + t = i + s) :
    Supp (fun c => deg' c = j) (f c) :=
  Gr.supp hf (p := (· = i)) (q := (· = j)) hc fun _ _ h1 h2 => by omega

theorem Sh.comm_pr {deg : B → ℕ} {deg' : C → ℕ} {s t : ℕ} {f : Mp B C} (hf : Sh deg deg' s t f)
    {i j : ℕ} (hij : j + t = i + s) (c : Ch B) :
    pr (fun c => deg' c = j) (f c) = f (pr (fun b => deg b = i) c) := by
  have : (pr (fun c => deg' c = j)) ∘ₗ f = f ∘ₗ pr (fun b => deg b = i) := by
    apply mp_ext; intro b
    simp only [LinearMap.comp_apply, pr_bs]
    split_ifs with h
    · exact (hf.homog (c := bs b) (Supp.single (p := fun b => deg b = i) h 1) hij).pr_eq
    · rw [map_zero]
      ext c'; rw [pr_apply]; split_ifs with h'
      · by_contra hne; have := hf b c' hne; omega
      · rfl
  exact LinearMap.congr_fun this c

/-- Every chain is the sum of its homogeneous components. -/
theorem sum_pr_deg (deg : B → ℕ) (c : Ch B) :
    ∃ N, ∀ M, N ≤ M → ∑ i ∈ Finset.range M, pr (fun b => deg b = i) c = c := by
  refine ⟨c.support.sup deg + 1, fun M hM => ?_⟩
  ext b
  rw [Finsupp.finsetSum_apply]
  by_cases hb : c b = 0
  · simp [pr_apply, hb]
  · have hm : deg b ∈ Finset.range M := Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_succ_of_le
      (Finset.le_sup (f := deg) (Finsupp.mem_support_iff.2 hb))) hM)
    rw [Finset.sum_eq_single_of_mem (deg b) hm fun i _ hi => by rw [pr_apply, ite_eq_right (Ne.symm hi)]]
    rw [pr_apply, ite_eq_left rfl]

/-! ### Norms -/

/-- The `ℓ¹` norm. -/
def nrm (c : Ch B) : ℕ := ∑ b ∈ c.support, (c b).natAbs

theorem nrm_eq_sum (c : Ch B) {s : Finset B} (hs : c.support ⊆ s) :
    nrm c = ∑ b ∈ s, (c b).natAbs :=
  Finset.sum_subset hs fun b _ hb => by simp [Finsupp.notMem_support_iff.1 hb]

@[simp] theorem nrm_zero : nrm (0 : Ch B) = 0 := by simp [nrm]

theorem nrm_add_le (c d : Ch B) : nrm (c + d) ≤ nrm c + nrm d := by
  rw [nrm_eq_sum (c + d) Finsupp.support_add, nrm_eq_sum c Finset.subset_union_left,
    nrm_eq_sum d (Finset.subset_union_right (s₁ := c.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => Int.natAbs_add_le _ _

@[simp] theorem nrm_neg (c : Ch B) : nrm (-c) = nrm c := by simp [nrm]

theorem nrm_sub_le (c d : Ch B) : nrm (c - d) ≤ nrm c + nrm d := by
  rw [sub_eq_add_neg, ← nrm_neg d]; exact nrm_add_le _ _

@[simp] theorem nrm_smul (a : ℤ) (c : Ch B) : nrm (a • c) = a.natAbs * nrm c := by
  rw [nrm_eq_sum (a • c) Finsupp.support_smul, nrm, Finset.mul_sum]
  simp [Int.natAbs_mul]

@[simp] theorem nrm_single (b : B) (a : ℤ) : nrm (single b a) = a.natAbs := by
  rw [nrm_eq_sum _ Finsupp.support_single_subset]; simp

theorem nrm_sum_le {ι : Type*} (t : Finset ι) (f : ι → Ch B) :
    nrm (∑ i ∈ t, f i) ≤ ∑ i ∈ t, nrm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nrm_add_le _ _).trans (by omega)

theorem nrm_map_le {p : B → Prop} {c : Ch B} (hc : Supp p c) (f : Mp B C) {M : ℕ}
    (hf : ∀ b, p b → nrm (f (bs b)) ≤ M) : nrm (f c) ≤ M * nrm c := by
  rw [map_eq_sum, show M * nrm c = ∑ b ∈ c.support, M * (c b).natAbs from Finset.mul_sum ..]
  refine (nrm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [nrm_smul, mul_comm]
  exact Nat.mul_le_mul_right _ (hf b (hc.mem hb))

/-- `f` has operator norm at most `M`. -/
def Bd (M : ℕ) (f : Mp B C) : Prop := ∀ b, nrm (f (bs b)) ≤ M

namespace Bd
variable {M N : ℕ} {f g : Mp B C}
theorem le (hf : Bd M f) (c : Ch B) : nrm (f c) ≤ M * nrm c :=
  nrm_map_le (p := fun _ => True) (fun _ _ => trivial) f fun b _ => hf b
theorem mono (hf : Bd M f) (h : M ≤ N) : Bd N f := fun b => (hf b).trans h
theorem comp {g : Mp C D} (hg : Bd N g) (hf : Bd M f) : Bd (N * M) (g ∘ₗ f) :=
  fun b => (hg.le _).trans (Nat.mul_le_mul_left _ (hf b))
theorem add (hf : Bd M f) (hg : Bd N g) : Bd (M + N) (f + g) :=
  fun b => (nrm_add_le _ _).trans (Nat.add_le_add (hf b) (hg b))
theorem sub (hf : Bd M f) (hg : Bd N g) : Bd (M + N) (f - g) :=
  fun b => (nrm_sub_le _ _).trans (Nat.add_le_add (hf b) (hg b))
theorem neg (hf : Bd M f) : Bd M (-f) := fun b => by simpa using hf b
theorem zero : Bd M (0 : Mp B C) := fun b => by simp
theorem id : Bd 1 (LinearMap.id : Mp B B) := fun b => by simp
theorem pr (p : B → Prop) : Bd 1 (pr p) := fun b => by rw [pr_bs]; split_ifs <;> simp
end Bd

theorem nrm_pr_le (p : B → Prop) (c : Ch B) : nrm (pr p c) ≤ nrm c := by
  simpa using (Bd.pr p).le c

/-! ### Pushforward along maps of bases -/

def push (e : B → C) : Mp B C := lin fun b => bs (e b)

@[simp] theorem push_single (e : B → C) (b : B) (a : ℤ) : push e (single b a) = single (e b) a := by
  simp [push]

theorem bd_push (e : B → C) : Bd 1 (push e) := fun b => by simp

theorem supp_push {p : B → Prop} {q : C → Prop} {c : Ch B} (e : B → C) (h : Supp p c)
    (he : ∀ b, p b → q (e b)) : Supp q (push e c) :=
  h.map _ fun b hb => by rw [push_single]; exact Supp.single (he b hb) 1

theorem push_push (e : B → C) (e' : C → D) (c : Ch B) : push e' (push e c) = push (e' ∘ e) c := by
  have : push e' ∘ₗ push e = push (e' ∘ e) := mp_ext fun b => by simp
  exact LinearMap.congr_fun this c

/-! ### Direct sums -/

/-- A decomposition of the basis `S` as the disjoint union of the images of `B` and `C`. -/
structure Spl (B C S : Type*) where
  e : B ⊕ C ≃ S

namespace Spl
variable {S : Type*} (σ : Spl B C S)

def l (b : B) : S := σ.e (.inl b)
def r (c : C) : S := σ.e (.inr c)

def inl : Mp B S := push σ.l
def inr : Mp C S := push σ.r
def fst : Mp S B := lin fun s => Sum.elim bs (fun _ => 0) (σ.e.symm s)
def snd : Mp S C := lin fun s => Sum.elim (fun _ => 0) bs (σ.e.symm s)

@[simp] theorem fst_inl (x : Ch B) : σ.fst (σ.inl x) = x := by
  have : σ.fst ∘ₗ σ.inl = LinearMap.id := mp_ext fun b => by simp [fst, inl, l]
  exact LinearMap.congr_fun this x
@[simp] theorem snd_inr (x : Ch C) : σ.snd (σ.inr x) = x := by
  have : σ.snd ∘ₗ σ.inr = LinearMap.id := mp_ext fun b => by simp [snd, inr, r]
  exact LinearMap.congr_fun this x
@[simp] theorem fst_inr (x : Ch C) : σ.fst (σ.inr x) = 0 := by
  have : σ.fst ∘ₗ σ.inr = 0 := mp_ext fun b => by simp [fst, inr, r]
  exact LinearMap.congr_fun this x
@[simp] theorem snd_inl (x : Ch B) : σ.snd (σ.inl x) = 0 := by
  have : σ.snd ∘ₗ σ.inl = 0 := mp_ext fun b => by simp [snd, inl, l]
  exact LinearMap.congr_fun this x

theorem cases (s : S) : (∃ b, s = σ.l b) ∨ ∃ c, s = σ.r c := by
  obtain ⟨b | c, rfl⟩ := σ.e.surjective s
  · exact .inl ⟨b, rfl⟩
  · exact .inr ⟨c, rfl⟩

@[simp] theorem inl_single (b : B) (a : ℤ) : σ.inl (single b a) = single (σ.l b) a := push_single ..
@[simp] theorem inr_single (b : C) (a : ℤ) : σ.inr (single b a) = single (σ.r b) a := push_single ..
@[simp] theorem fst_l (b : B) (a : ℤ) : σ.fst (single (σ.l b) a) = single b a := by simp [fst, l]
@[simp] theorem fst_r (b : C) (a : ℤ) : σ.fst (single (σ.r b) a) = 0 := by simp [fst, r]
@[simp] theorem snd_l (b : B) (a : ℤ) : σ.snd (single (σ.l b) a) = 0 := by simp [snd, l]
@[simp] theorem snd_r (b : C) (a : ℤ) : σ.snd (single (σ.r b) a) = single b a := by simp [snd, r]

theorem total (x : Ch S) : σ.inl (σ.fst x) + σ.inr (σ.snd x) = x := by
  have : σ.inl ∘ₗ σ.fst + σ.inr ∘ₗ σ.snd = LinearMap.id := mp_ext fun s => by
    rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> simp
  exact LinearMap.congr_fun this x

theorem ext {x y : Ch S} (h1 : σ.fst x = σ.fst y) (h2 : σ.snd x = σ.snd y) : x = y := by
  rw [← σ.total x, ← σ.total y, h1, h2]

/-- The map into the sum with components `f`, `g`. -/
def pair (f : Mp D B) (g : Mp D C) : Mp D S := σ.inl ∘ₗ f + σ.inr ∘ₗ g
/-- The map out of the sum with components `f`, `g`. -/
def copair {M : Type*} [AddCommGroup M] (f : Ch B →ₗ[ℤ] M) (g : Ch C →ₗ[ℤ] M) : Ch S →ₗ[ℤ] M :=
  f ∘ₗ σ.fst + g ∘ₗ σ.snd

@[simp] theorem fst_pair (f : Mp D B) (g : Mp D C) (x : Ch D) : σ.fst (σ.pair f g x) = f x := by
  simp [pair]
@[simp] theorem snd_pair (f : Mp D B) (g : Mp D C) (x : Ch D) : σ.snd (σ.pair f g x) = g x := by
  simp [pair]
@[simp] theorem copair_apply {M : Type*} [AddCommGroup M] (f : Ch B →ₗ[ℤ] M) (g : Ch C →ₗ[ℤ] M)
    (x : Ch S) : σ.copair f g x = f (σ.fst x) + g (σ.snd x) := rfl

theorem bd_pair {f : Mp D B} {g : Mp D C} {M N : ℕ} (hf : Bd M f) (hg : Bd N g) :
    Bd (M + N) (σ.pair f g) := by
  have := ((bd_push σ.l).comp hf).add ((bd_push σ.r).comp hg)
  simpa [pair, inl, inr] using this

theorem bd_out {f : Mp B E} {g : Mp C E} {M N : ℕ} (hf : Bd M f) (hg : Bd N g) :
    Bd (M + N) (σ.copair f g) := fun s => by
  rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩
  · simpa using (hf b).trans (Nat.le_add_right _ N)
  · simpa using (hg c).trans (Nat.le_add_left _ M)

theorem supp_iff {p : S → Prop} {x : Ch S} :
    Supp p x ↔ Supp (fun b => p (σ.l b)) (σ.fst x) ∧ Supp (fun c => p (σ.r c)) (σ.snd x) := by
  constructor
  · intro h
    constructor
    · exact h.map _ fun s hs => by
        rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩
        · rw [fst_l]; exact Supp.single (p := fun b => p (σ.l b)) hs 1
        · rw [fst_r]; exact Supp.zero
    · exact h.map _ fun s hs => by
        rcases σ.cases s with ⟨b, rfl⟩ | ⟨c, rfl⟩
        · rw [snd_l]; exact Supp.zero
        · rw [snd_r]; exact Supp.single (p := fun c => p (σ.r c)) hs 1
  · rintro ⟨h1, h2⟩
    rw [← σ.total x]
    exact (supp_push _ h1 fun _ h => h).add (supp_push _ h2 fun _ h => h)

/-- Degree function on the sum. -/
def deg (dB : B → ℕ) (dC : C → ℕ) (s : S) : ℕ := Sum.elim dB dC (σ.e.symm s)
@[simp] theorem deg_l (dB : B → ℕ) (dC : C → ℕ) (b : B) : σ.deg dB dC (σ.l b) = dB b := by simp [deg, l]
@[simp] theorem deg_r (dB : B → ℕ) (dC : C → ℕ) (b : C) : σ.deg dB dC (σ.r b) = dC b := by simp [deg, r]

/-- The mapping cone differential `(x, y) ↦ (-dX x, f x + dY y)`. -/
def cone (dX : Mp B B) (dY : Mp C C) (f : Mp B C) : Mp S S :=
  σ.pair (-(dX ∘ₗ σ.fst)) (f ∘ₗ σ.fst + dY ∘ₗ σ.snd)

@[simp] theorem fst_cone (dX : Mp B B) (dY : Mp C C) (f : Mp B C) (x : Ch S) :
    σ.fst (σ.cone dX dY f x) = -dX (σ.fst x) := by simp [cone]
@[simp] theorem snd_cone (dX : Mp B B) (dY : Mp C C) (f : Mp B C) (x : Ch S) :
    σ.snd (σ.cone dX dY f x) = f (σ.fst x) + dY (σ.snd x) := by simp [cone]

end Spl

def splSum (B C : Type*) : Spl B C (B ⊕ C) := ⟨Equiv.refl _⟩

end
end CheapRebuilding
