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

public import CriticalFPP.Graph

/-!
# Local events in an infinite product

Expectations of functions of finitely many coordinates of an infinite product of coins,
independence for disjoint supports, and the Harris inequality.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CriticalFPP.Proof
open Finset Real MeasureTheory ProbabilityTheory Filter Topology
open Classical

noncomputable section

/-! ### Local functions on an infinite product of coins -/

section Loc
variable {ι : Type*}

def upd {α : Type*} (ω : ι → α) (e : ι) (b : α) : ι → α := fun i => if i = e then b else ω i
@[simp] lemma upd_self {α : Type*} (ω : ι → α) (e : ι) (b : α) : upd ω e b e = b := by simp [upd]
lemma upd_ne {α : Type*} {i e : ι} (h : i ≠ e) (b : α) (ω : ι → α) : upd ω e b i = ω i := by
  simp [upd, h]
lemma upd_idem {α : Type*} (ω : ι → α) (e : ι) (b c : α) : upd (upd ω e b) e c = upd ω e c := by
  funext i; by_cases h : i = e <;> simp [upd, h]
lemma upd_eq {α : Type*} (ω : ι → α) (e : ι) : upd ω e (ω e) = ω := by
  funext i; by_cases h : i = e <;> simp [upd, h]
lemma upd_comp {α : Type*} {σ : ι → ι} (hσ : Function.Injective σ) (ω : ι → α) (e : ι) (b : α) :
    upd ω (σ e) b ∘ σ = upd (ω ∘ σ) e b := by
  funext i; simp [upd, hσ.eq_iff]

/-- Average over fresh values of the coordinates in a list. -/
def avg (p : ℝ) : List ι → ((ι → Bool) → ℝ) → (ι → Bool) → ℝ
  | [], f, ω => f ω
  | e :: l, f, ω => p * avg p l f (upd ω e true) +
      (1 - p) * avg p l f (upd ω e false)

/-- `f` depends only on the coordinates in `s`. -/
def Dep {α : Type*} (s : Set ι) (f : (ι → Bool) → α) : Prop :=
  ∀ ω ω', (∀ e ∈ s, ω e = ω' e) → f ω = f ω'

lemma Dep.mono {α : Type*} {s t : Set ι} {f : (ι → Bool) → α} (h : Dep s f) (hst : s ⊆ t) :
    Dep t f := fun ω ω' H => h ω ω' fun e he => H e (hst he)

lemma Dep.map {α β : Type*} {s : Set ι} {f : (ι → Bool) → α} (h : Dep s f) (g : α → β) :
    Dep s fun ω => g (f ω) := fun ω ω' H => congrArg g (h ω ω' H)

lemma Dep.and {s t : Set ι} {f g : (ι → Bool) → Prop} (hf : Dep s f) (hg : Dep t g) :
    Dep (s ∪ t) fun ω => f ω ∧ g ω := fun ω ω' H => by
  simp only [hf ω ω' fun e he => H e (Or.inl he), hg ω ω' fun e he => H e (Or.inr he)]

variable (p : ℝ)

lemma avg_congr (l : List ι) {f g : (ι → Bool) → ℝ} (h : ∀ ω, f ω = g ω) (ω : ι → Bool) :
    avg p l f ω = avg p l g ω := by rw [funext h]

lemma avg_const (l : List ι) (c : ℝ) (ω : ι → Bool) : avg p l (fun _ => c) ω = c := by
  induction l generalizing ω with
  | nil => rfl
  | cons e l ih => simp only [avg, ih]; ring

lemma avg_add (l : List ι) (f g : (ι → Bool) → ℝ) (ω : ι → Bool) :
    avg p l (fun ω => f ω + g ω) ω = avg p l f ω + avg p l g ω := by
  induction l generalizing ω with
  | nil => rfl
  | cons e l ih => simp only [avg, ih]; ring

lemma avg_mul_left (l : List ι) (c : ℝ) (f : (ι → Bool) → ℝ) (ω : ι → Bool) :
    avg p l (fun ω => c * f ω) ω = c * avg p l f ω := by
  induction l generalizing ω with
  | nil => rfl
  | cons e l ih => simp only [avg, ih]; ring

lemma avg_sum {κ : Type*} (l : List ι) (s : Finset κ) (f : κ → (ι → Bool) → ℝ) (ω : ι → Bool) :
    avg p l (fun ω => ∑ i ∈ s, f i ω) ω = ∑ i ∈ s, avg p l (f i) ω := by
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | insert i s hi ih => simp only [sum_insert hi, avg_add, ih]

lemma avg_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ι) {f g : (ι → Bool) → ℝ}
    (h : ∀ ω, f ω ≤ g ω) (ω : ι → Bool) : avg p l f ω ≤ avg p l g ω := by
  induction l generalizing ω with
  | nil => exact h ω
  | cons e l ih =>
    simp only [avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) h0)
      (mul_le_mul_of_nonneg_left (ih _) (by linarith))

lemma avg_le_const {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ι) {f : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ ω, f ω ≤ c) (ω : ι → Bool) : avg p l f ω ≤ c :=
  (avg_mono h0 h1 l h ω).trans_eq (avg_const p l c ω)

lemma const_le_avg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ι) {f : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ ω, c ≤ f ω) (ω : ι → Bool) : c ≤ avg p l f ω :=
  (avg_const p l c ω).symm.trans_le (avg_mono h0 h1 l h ω)

lemma avg_append (l l' : List ι) (f : (ι → Bool) → ℝ) (ω : ι → Bool) :
    avg p (l ++ l') f ω = avg p l (avg p l' f) ω := by
  induction l generalizing ω with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append, avg, ih]

/-- `avg` ignores coordinates outside `s ∪ l`. -/
lemma avg_dep {s : Set ι} {f : (ι → Bool) → ℝ} (hf : Dep s f) (l : List ι) :
    Dep (s \ {e | e ∈ l}) (avg p l f) := by
  induction l with
  | nil => exact hf.mono fun e he => ⟨he, by simp⟩
  | cons e l ih =>
    intro ω ω' H
    have : ∀ b, avg p l f (upd ω e b) = avg p l f (upd ω' e b) := by
      intro b
      refine ih _ _ fun i hi => ?_
      by_cases hie : i = e
      · subst hie; simp
      · rw [upd_ne hie, upd_ne hie]
        exact H i ⟨hi.1, by simp only [Set.mem_ofPred_eq, List.mem_cons, not_or]; exact ⟨hie, hi.2⟩⟩
    simp only [avg, this]

lemma avg_of_dep {s : Set ι} {f : (ι → Bool) → ℝ} (hf : Dep s f) (l : List ι)
    (hl : ∀ e ∈ l, e ∉ s) (ω : ι → Bool) : avg p l f ω = f ω := by
  induction l generalizing ω with
  | nil => rfl
  | cons e l ih =>
    have : ∀ b, f (upd ω e b) = f ω := fun b => hf _ _ fun i hi =>
      upd_ne (fun (h : i = e) => hl e (by simp) (h ▸ hi)) _ _
    simp only [avg, ih fun i hi => hl i (by simp [hi]), this]; ring

lemma avg_eq_of_dep {f : (ι → Bool) → ℝ} {l : List ι} (hf : Dep {e | e ∈ l} f)
    (ω ω' : ι → Bool) : avg p l f ω = avg p l f ω' :=
  avg_dep p hf l ω ω' fun _ he => absurd he.1 he.2

/-- Local expectation. -/
def Ex (l : List ι) (f : (ι → Bool) → ℝ) : ℝ := avg p l f fun _ => false

/-- Local probability. -/
def Pr (l : List ι) (f : (ι → Bool) → Prop) : ℝ := Ex p l fun ω => ind (f ω)

lemma Pr_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ι) (f : (ι → Bool) → Prop) :
    0 ≤ Pr p l f := const_le_avg h0 h1 l (fun _ => ind_nonneg _) _
lemma Pr_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ι) (f : (ι → Bool) → Prop) :
    Pr p l f ≤ 1 := avg_le_const h0 h1 l (fun _ => ind_le_one _) _
lemma Pr_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (l : List ι) {f g : (ι → Bool) → Prop}
    (h : ∀ ω, f ω → g ω) : Pr p l f ≤ Pr p l g := avg_mono h0 h1 l (fun ω => ind_mono (h ω)) _

lemma avg_congr_on (l : List ι) {f g : (ι → Bool) → ℝ} (ω : ι → Bool)
    (h : ∀ ω', (∀ i, i ∉ l → ω' i = ω i) → f ω' = g ω') : avg p l f ω = avg p l g ω := by
  induction l generalizing ω with
  | nil => exact h ω fun _ _ => rfl
  | cons e l ih =>
    have : ∀ b, avg p l f (upd ω e b) = avg p l g (upd ω e b) := fun b =>
      ih _ fun ω' H => h ω' fun i hi => by
        simp only [List.mem_cons, not_or] at hi
        rw [H i hi.2, upd_ne hi.1]
    simp only [avg, this]

/-- Independence for disjoint supports. -/
lemma Ex_mul {l l' : List ι} {f g : (ι → Bool) → ℝ} (hf : Dep {e | e ∈ l} f)
    (hg : Dep {e | e ∈ l'} g) (hd : ∀ e ∈ l', e ∉ l) :
    Ex p (l ++ l') (fun ω => f ω * g ω) = Ex p l f * Ex p l' g := by
  have : avg p l' (fun ω => f ω * g ω) = fun ω => Ex p l' g * f ω := by
    funext ω
    rw [avg_congr_on p l' ω (g := fun ω' => f ω * g ω') fun ω' H => by
        rw [hf ω' ω fun i hi => H i fun h => hd i h hi],
      avg_mul_left, mul_comm, avg_eq_of_dep p hg ω (fun _ => false)]
    rfl
  rw [Ex, avg_append, this, avg_mul_left, mul_comm]; rfl

lemma Pr_and {l l' : List ι} {f g : (ι → Bool) → Prop} (hf : Dep {e | e ∈ l} f)
    (hg : Dep {e | e ∈ l'} g) (hd : ∀ e ∈ l', e ∉ l) :
    Pr p (l ++ l') (fun ω => f ω ∧ g ω) = Pr p l f * Pr p l' g := by
  simp only [Pr, ind_and]
  exact Ex_mul p (hf.map ind) (hg.map ind) hd

/-- Increasing events. -/
def Incr (f : (ι → Bool) → Prop) : Prop := ∀ ω ω', (∀ e, ω e = true → ω' e = true) → f ω → f ω'

lemma upd_mono {ω ω' : ι → Bool} (h : ∀ e, ω e = true → ω' e = true) (e : ι) {b b' : Bool}
    (hb : b = true → b' = true) :
    ∀ i, upd ω e b i = true → upd ω' e b' i = true := by
  intro i
  by_cases hi : i = e
  · subst hi; simpa using hb
  · rw [upd_ne hi, upd_ne hi]; exact h i

lemma avg_incr {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ ω ω', (∀ e, ω e = true → ω' e = true) → f ω ≤ f ω') (l : List ι) {ω ω' : ι → Bool}
    (h : ∀ e, ω e = true → ω' e = true) : avg p l f ω ≤ avg p l f ω' := by
  induction l generalizing ω ω' with
  | nil => exact hf _ _ h
  | cons e l ih =>
    simp only [avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (upd_mono h e id)) h0)
      (mul_le_mul_of_nonneg_left (ih (upd_mono h e id)) (by linarith))

/-- Harris inequality. -/
lemma harris {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : (ι → Bool) → ℝ}
    (hf : ∀ ω ω', (∀ e, ω e = true → ω' e = true) → f ω ≤ f ω')
    (hg : ∀ ω ω', (∀ e, ω e = true → ω' e = true) → g ω ≤ g ω') (l : List ι) (ω : ι → Bool) :
    avg p l f ω * avg p l g ω ≤ avg p l (fun ω => f ω * g ω) ω := by
  induction l generalizing ω with
  | nil => exact le_rfl
  | cons e l ih =>
    simp only [avg]
    have hm := upd_mono (ω := ω) (ω' := ω) (fun _ h => h) e (b := false) (b' := true) (by simp)
    have a1 := avg_incr h0 h1 hf l hm
    have a2 := avg_incr h0 h1 hg l hm
    have b1 := mul_le_mul_of_nonneg_left (ih (upd ω e true)) h0
    have b2 := mul_le_mul_of_nonneg_left (ih (upd ω e false)) (sub_nonneg.2 h1)
    have c := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1))
      (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 a2))
    nlinarith

lemma Incr.ind {f : (ι → Bool) → Prop} (hf : Incr f) :
    ∀ ω ω', (∀ e, ω e = true → ω' e = true) → ind (f ω) ≤ ind (f ω') :=
  fun ω ω' h => ind_mono (hf ω ω' h)

lemma Pr_harris {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : (ι → Bool) → Prop} (hf : Incr f)
    (hg : Incr g) (l : List ι) : Pr p l f * Pr p l g ≤ Pr p l fun ω => f ω ∧ g ω := by
  simp only [Pr, Ex, ind_and]
  exact harris h0 h1 hf.ind hg.ind l _

lemma avg_mono_p {p q : ℝ} (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ ω ω', (∀ e, ω e = true → ω' e = true) → f ω ≤ f ω') (l : List ι) (ω : ι → Bool) :
    avg p l f ω ≤ avg q l f ω := by
  induction l generalizing ω with
  | nil => exact le_rfl
  | cons e l ih =>
    simp only [avg]
    have hm := upd_mono (ω := ω) (ω' := ω) (fun _ h => h) e (b := false) (b' := true) (by simp)
    have a1 := avg_incr (h0.trans hpq) h1 hf l hm
    have b1 := mul_le_mul_of_nonneg_left (ih (upd ω e true)) h0
    have b2 := mul_le_mul_of_nonneg_left (ih (upd ω e false))
      (sub_nonneg.2 (hpq.trans h1))
    have c := mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 a1)
    nlinarith

lemma avg_cont (l : List ι) (f : (ι → Bool) → ℝ) (ω : ι → Bool) :
    Continuous fun p => avg p l f ω := by
  induction l generalizing ω with
  | nil => exact continuous_const
  | cons e l ih =>
    simp only [avg]
    exact (continuous_id.mul (ih _)).add ((continuous_const.sub continuous_id).mul (ih _))

/-- Invariance under an injective relabelling. -/
lemma avg_map {σ : ι → ι} (hσ : Function.Injective σ) (l : List ι) (f : (ι → Bool) → ℝ)
    (ω : ι → Bool) : avg p (l.map σ) (fun ω => f (ω ∘ σ)) ω = avg p l f (ω ∘ σ) := by
  induction l generalizing ω with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, avg, ih, upd_comp hσ]

lemma Pr_map {σ : ι → ι} (hσ : Function.Injective σ) (l : List ι) (f : (ι → Bool) → Prop) :
    Pr p (l.map σ) (fun ω => f (ω ∘ σ)) = Pr p l f := avg_map p hσ l (fun ω => ind (f ω)) _

/-- Probability that all coordinates of a list take a given value. -/
lemma avg_all (b : Bool) (l : List ι) (hl : l.Nodup) (ω : ι → Bool) :
    avg p l (fun ω => ind (∀ e ∈ l, ω e = b)) ω = (if b then p else 1 - p) ^ l.length := by
  induction l generalizing ω with
  | nil => simp [avg, ind]
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    have key : ∀ c, avg p l (fun ω => ind (∀ i ∈ e :: l, ω i = b)) (upd ω e c) =
        ind (c = b) * (if b then p else 1 - p) ^ l.length := by
      intro c
      rw [← ih hl.2 (upd ω e c), ← avg_mul_left]
      refine avg_congr_on p l _ fun ω' H => ?_
      rw [← ind_and]
      refine ind_congr ?_
      rw [List.forall_mem_cons, H e hl.1, upd_self]
    simp only [avg, key, List.length_cons, pow_succ]
    cases b <;> simp [ind] <;> ring

/-! ### Bridge to measures -/

variable [Countable ι]

def pm (ι : Type*) (p : ℝ) : Measure (ι → Bool) :=
  Measure.infinitePi fun _ : ι => bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p)

instance : IsProbabilityMeasure (pm ι p) := by unfold pm; infer_instance

/-- Extend a finite configuration by `false`. -/
def ext' (s : Finset ι) (v : s → Bool) : ι → Bool := fun e => if h : e ∈ s then v ⟨e, h⟩ else false

lemma ext'_restrict {α : Type*} {s : Finset ι} {f : (ι → Bool) → α} (hf : Dep (s : Set ι) f)
    (ω : ι → Bool) : f (ext' s (s.restrict ω)) = f ω :=
  hf _ _ fun e he => by simp [ext', Finset.mem_coe.1 he]

lemma meas_dep {s : Finset ι} {f : (ι → Bool) → ℝ} (hf : Dep (s : Set ι) f) : Measurable f := by
  have : f = fun ω => f (ext' s (s.restrict ω)) := funext fun ω => (ext'_restrict hf ω).symm
  rw [this]
  exact (measurable_of_countable fun v => f (ext' s v)).comp (Finset.measurable_restrict s)

lemma int_dep {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {s : Finset ι} {f : (ι → Bool) → ℝ}
    (hf : Dep (s : Set ι) f) :
    Integrable f (pm ι p) ∧
      ∫ ω, f ω ∂pm ι p = ex (fun _ : s => p) fun v => f (ext' s v) := by
  have hm : MeasurePreserving s.restrict (pm ι p) (coins fun _ : s => p) :=
    ⟨Finset.measurable_restrict s, Measure.infinitePi_map_restrict _⟩
  have : f = (fun v => f (ext' s v)) ∘ s.restrict := funext fun ω => (ext'_restrict hf ω).symm
  rw [← int_coins (fun _ => ⟨h0, h1⟩), ← hm.map_eq, integral_map hm.measurable.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  conv => enter [1, 1]; rw [this]
  refine ⟨(hm.integrable_comp (g := fun v => f (ext' s v))
    (measurable_of_countable _).aestronglyMeasurable).2 Integrable.of_finite, ?_⟩
  exact congrArg (fun g => ∫ ω, g ω ∂pm ι p) this

lemma ex_avg (p : ℝ) (s : Finset ι) (l : List ι) (hl : l.Nodup) (hs : ∀ e ∈ l, e ∈ s)
    (f : (ι → Bool) → ℝ) :
    ex (fun _ : s => p) (fun v => avg p l f (ext' s v)) = ex (fun _ : s => p) fun v => f (ext' s v) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    have he := hs e (by simp)
    rw [← ih hl.2 fun i hi => hs i (by simp [hi])]
    have hind : ∀ b v v', (∀ i, i ≠ (⟨e, he⟩ : s) → v i = v' i) →
        avg p l f (upd (ext' s v) e b) = avg p l f (upd (ext' s v') e b) := by
      intro b v v' H
      congr 1; funext i
      by_cases hi : i = e
      · subst hi; simp
      · rw [upd_ne hi, upd_ne hi]
        by_cases his : i ∈ s
        · simp only [ext', his, dite_true]
          exact H _ fun h => hi (congrArg Subtype.val h)
        · simp [ext', his]
    rw [ex_split' _ ⟨e, he⟩ (fun v => avg p l f (ext' s v)) _ _ (hind true) (hind false) ?_ ?_]
    · simp only [avg, ex_add, ex_mul_left]
    · intro v hv
      have : ext' s v e = true := by simp [ext', he, hv]
      rw [← this, upd_eq]
    · intro v hv
      have : ext' s v e = false := by simp [ext', he, hv]
      rw [← this, upd_eq]

lemma int_Ex {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {l : List ι} (hl : l.Nodup) {f : (ι → Bool) → ℝ}
    (hf : Dep {e | e ∈ l} f) : Integrable f (pm ι p) ∧ ∫ ω, f ω ∂pm ι p = Ex p l f := by
  have hf' : Dep (l.toFinset : Set ι) f := hf.mono fun e he => by simpa using he
  obtain ⟨h2, h3⟩ := int_dep h0 h1 hf'
  refine ⟨h2, ?_⟩
  rw [h3, ← ex_avg p _ l hl (fun e he => List.mem_toFinset.2 he),
    ex_congr _ fun v => avg_eq_of_dep p hf _ (fun _ => false), ex_const]
  rfl

lemma meas_Pr {l : List ι} {f : (ι → Bool) → Prop} (hf : Dep {e | e ∈ l} f) :
    MeasurableSet {ω | f ω} := by
  have hf' : Dep (l.toFinset : Set ι) fun ω => ind (f ω) :=
    (hf.map ind).mono fun e he => by simpa using he
  have : {ω | f ω} = (fun ω => ind (f ω)) ⁻¹' {1} := by
    ext ω; by_cases h : f ω <;> simp [ind, h]
  rw [this]; exact meas_dep hf' (measurableSet_singleton _)

lemma real_Pr {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {l : List ι} (hl : l.Nodup)
    {f : (ι → Bool) → Prop} (hf : Dep {e | e ∈ l} f) : (pm ι p).real {ω | f ω} = Pr p l f := by
  rw [Pr, ← (int_Ex h0 h1 hl (hf.map ind)).2, ← integral_indicator_one (meas_Pr hf)]
  congr 1 <;> simp [ind, h]

lemma Pr_irrel {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {l l' : List ι} (hl : l.Nodup) (hl' : l'.Nodup)
    {f : (ι → Bool) → Prop} (hf : Dep {e | e ∈ l} f) (hf' : Dep {e | e ∈ l'} f) :
    Pr p l f = Pr p l' f := by
  rw [← real_Pr h0 h1 hl hf, real_Pr h0 h1 hl' hf']

end Loc
end
end CriticalFPP.Proof

