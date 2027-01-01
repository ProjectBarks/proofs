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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.Mod.Greedy
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The combinatorial core of Lemma 20(b)

Everything is written additively. A point `x : UMat G` is a `2 × 4` matrix with unit entries:
`x a p b` is the entry in row `a` and in the column of sign `b` of the plane `p`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace LayerExclusion.Mod

open Finset

/-- `2 × 4` matrices with unit entries, written additively. -/
abbrev UMat (G : Type*) := Bool → Bool → Bool → G

/-- The index of a plane. -/
def pl (p : Bool) : Fin 3 := if p then 2 else 1

variable {G : Type*} [AddCommGroup G]

/-- `g` or `-g`. -/
def sg (g : G) (a : Bool) : G := if a then -g else g

/-- Translation by a fixed matrix. -/
def sh (w x : UMat G) : UMat G := fun a p b => w a p b + x a p b

/-- The torus action. -/
def act (d : Fin 3 → G) (x : UMat G) : UMat G := sh (fun a p b => sg (d 0) a - sg (d (pl p)) b) x

/-- A shift depending only on the plane. -/
def psh (r : Bool → G) (x : UMat G) : UMat G := sh (fun _ p _ => r p) x

/-- The action of `ε`. -/
def eact (e : Fin 3 → G) (x : UMat G) : UMat G := psh (fun p => e 0 - e (pl p)) x

/-- Scalar multiplication. -/
def sc (w : G) (x : UMat G) : UMat G := psh (fun _ => w) x

/-- The action of `c`. -/
def cact (κ x : UMat G) : UMat G := fun a p b => κ a p b + x (!a) p (!b)

/-- The four points `x`, `c x`, `ε x`, `c ε x`. -/
def quad (κ : UMat G) (e : Fin 3 → G) (i : Bool × Bool) (x : UMat G) : UMat G :=
  let y := if i.2 then eact e x else x
  if i.1 then cact κ y else y

/-- `y` lies in the orbit of `x` under `t`. -/
def SameOrb (t : Fin 3 → G) (x y : UMat G) : Prop := ∃ n : ℕ, act (n • t) x = y

/-- Ratios transforming by `4 dᵢ`. -/
def rat (x : UMat G) : Fin 3 → G :=
  ![x false false false + x false false true - (x true false false + x true false true),
    x false false true + x true false true - (x false false false + x true false false),
    x false true true + x true true true - (x false true false + x true true false)]

theorem rat_act (d : Fin 3 → G) (x : UMat G) (i : Fin 3) : rat (act d x) i = 4 • d i + rat x i := by
  fin_cases i <;> simp [rat, act, sh, sg, pl] <;> abel

theorem rat_psh (r : Bool → G) (x : UMat G) : rat (psh r x) = rat x := by
  funext i; fin_cases i <;> simp [rat, psh, sh] <;> abel

theorem rat_cact (κ x : UMat G) (i : Fin 3) : rat (cact κ x) i + rat x i = rat κ i := by
  fin_cases i <;> simp [rat, cact] <;> abel

theorem cact_psh (κ : UMat G) (r : Bool → G) (x : UMat G) : cact κ (psh r x) = psh r (cact κ x) := by
  funext a p b; simp only [cact, psh, sh]; abel

theorem quad_psh (κ : UMat G) (e : Fin 3 → G) (i : Bool × Bool) (r : Bool → G) (x : UMat G) :
    quad κ e i (psh r x) = psh r (quad κ e i x) := by
  obtain ⟨_ | _, _ | _⟩ := i <;> funext a p b <;> simp [quad, cact, eact, psh, sh] <;> abel

theorem quad_eq (κ : UMat G) (e : Fin 3 → G) (i : Bool × Bool) (x : UMat G) :
    quad κ e i x = psh (fun p => if i.2 then e 0 - e (pl p) else 0)
      (if i.1 then cact κ x else x) := by
  obtain ⟨_ | _, _ | _⟩ := i <;> funext a p b <;> simp [quad, cact, eact, psh, sh] <;> abel

theorem SameOrb.symm [Finite G] {t : Fin 3 → G} {x y : UMat G} (h : SameOrb t x y) :
    SameOrb t y x := by
  obtain ⟨n, rfl⟩ := h
  have hpos := addOrderOf_pos t
  refine ⟨(addOrderOf t - 1) * n, ?_⟩
  have h1 : ((addOrderOf t - 1) * n) • t + n • t = 0 := by
    rw [← add_nsmul, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, mul_nsmul,
      addOrderOf_nsmul_eq_zero, smul_zero]
  have h2 : ∀ i, (((addOrderOf t - 1) * n) • t) i = -(n • t) i := fun i =>
    eq_neg_of_add_eq_zero_left (by simpa using congrFun h1 i)
  funext a p b
  simp only [act, sh, h2]
  cases a <;> cases b <;> simp [sg] <;> abel

/-- If a torus element acts on `x` like a plane shift. -/
theorem of_act_eq {d : Fin 3 → G} {r r' : Bool → G} {x : UMat G}
    (h : act d (psh r x) = psh r' x) :
    (∀ i, 2 • d i = 0) ∧ ∀ p, d 0 - d (pl p) = r' p - r p := by
  refine ⟨fun i => ?_, fun p => ?_⟩
  · have key : ∀ p, 2 • d 0 = 0 ∧ 2 • d (pl p) = 0 := fun p => by
      have h00 := congrFun (congrFun (congrFun h false) p) false
      have h10 := congrFun (congrFun (congrFun h true) p) false
      have h01 := congrFun (congrFun (congrFun h false) p) true
      simp [act, psh, sh, sg] at h00 h10 h01
      rw [← sub_eq_zero] at h00 h10 h01
      constructor
      · rw [← sub_eq_zero.2 (congrArg₂ (· - ·) h00 h10)]; abel
      · rw [← sub_eq_zero.2 (congrArg₂ (· - ·) h01 h00)]; abel
    fin_cases i
    exacts [(key false).1, (key false).2, (key true).2]
  · have := congrFun (congrFun (congrFun h false) p) false
    simp only [act, psh, sh, sg] at this
    simp at this
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; abel

variable {F : Type*} [AddCommGroup F] [Fintype F]

/-- Hypotheses of Lemma 20(b). -/
structure Hyp (red : G →+ F) (neg : G) (t e : Fin 3 → G) : Prop where
  sq : ∀ s : G, 2 • s = 0 → s = 0 ∨ s = neg
  neg_ne : red neg ≠ 0
  no_neg : ∀ n : ℕ, ¬ ∀ i, red ((n • t) i) = red neg
  eps : red (2 • e 1) ≠ red (2 • e 2)

variable {red : G →+ F} {neg : G} {t e : Fin 3 → G}

theorem Hyp.free (H : Hyp red neg t e) {n : ℕ} {x : UMat G} (h : act (n • t) x = x) :
    n • t = 0 := by
  have h0 : ∀ y : UMat G, psh (fun _ => 0) y = y := fun y => by funext a p b; simp [psh, sh]
  obtain ⟨h1, h2⟩ := of_act_eq (r := fun _ => 0) (r' := fun _ => 0) (x := x) (d := n • t)
    (by rwa [h0])
  have e1 : (n • t) 0 = (n • t) 1 := by simpa [pl, sub_eq_zero] using h2 false
  have e2 : (n • t) 0 = (n • t) 2 := by simpa [pl, sub_eq_zero] using h2 true
  have hall : ∀ i, (n • t) i = (n • t) 0 := fun i => by
    fin_cases i
    exacts [rfl, e1.symm, e2.symm]
  rcases H.sq _ (h1 0) with h3 | h3
  · funext i; rw [hall, h3]; rfl
  · exact absurd (fun i => by rw [hall, h3]) (H.no_neg n)

theorem Hyp.two_eq (H : Hyp red neg t e) {s s' : G} (h : 2 • s = 0) (h' : 2 • s' = 0) :
    2 • (s - s') = 0 := by rw [smul_sub, h, h', sub_zero]

/-- `ε` moves every orbit. -/
theorem Hyp.not_eps (H : Hyp red neg t e) {n : ℕ} {x : UMat G}
    (h : act (n • t) (psh (fun _ => 0) x) = psh (fun p => e 0 - e (pl p)) x) : False := by
  obtain ⟨h1, h2⟩ := of_act_eq h
  have a1 := H.two_eq (h1 0) (h1 (pl false))
  have a2 := H.two_eq (h1 0) (h1 (pl true))
  rw [h2] at a1 a2
  simp only [pl, sub_zero, smul_sub, sub_eq_zero] at a1 a2
  simp at a1 a2
  exact H.eps (by rw [← a1, ← a2])

theorem Hyp.not_eps' (H : Hyp red neg t e) [Finite G] {x : UMat G}
    (h : SameOrb t (psh (fun p => e 0 - e (pl p)) x) (psh (fun _ => 0) x)) : False := by
  obtain ⟨n, hn⟩ := h.symm
  exact H.not_eps hn

/-- Principal scalars move to distinct orbits. -/
theorem Hyp.sc_inj (H : Hyp red neg t e) {w w' : G} (hw : red w = 0) (hw' : red w' = 0)
    {x : UMat G} (h : SameOrb t (sc w x) (sc w' x)) : w = w' := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨h1, h2⟩ := of_act_eq hn
  have a1 : 2 • (w' - w) = 0 := by rw [← h2 false]; exact H.two_eq (h1 0) (h1 _)
  rcases H.sq _ a1 with h3 | h3
  · exact (sub_eq_zero.1 h3).symm
  · exact absurd (by rw [← h3, map_sub, hw, hw', sub_zero]) H.neg_ne

/-- The condition that excludes coincidences between `x` and `c x`. -/
def Sep (t : Fin 3 → G) (κ x : UMat G) : Prop :=
  ∀ n : ℕ, ¬ ∀ i, 4 • (n • t) i + 2 • rat x i = rat κ i

theorem Hyp.distinct [Finite G] (H : Hyp red neg t e) {κ x : UMat G} (hs : Sep t κ x)
    {i j : Bool × Bool} (hij : i ≠ j) : ¬ SameOrb t (quad κ e i x) (quad κ e j x) := by
  intro h
  have key : ∀ (r r' : Bool → G), ¬ SameOrb t (psh r x) (psh r' (cact κ x)) := by
    rintro r r' ⟨n, hn⟩
    refine hs n fun k => ?_
    have := congrArg (fun y => rat y k) hn
    simp only [rat_act, rat_psh] at this
    rw [← rat_cact κ x k, ← this]; abel
  rw [quad_eq, quad_eq] at h
  obtain ⟨_ | _, _ | _⟩ := i <;> obtain ⟨_ | _, _ | _⟩ := j <;> simp only [Bool.false_eq_true,
    ↓reduceIte] at h
  · exact hij rfl
  · exact H.not_eps h.choose_spec
  · exact key _ _ h
  · exact key _ _ h
  · exact H.not_eps' h
  · exact hij rfl
  · exact key _ _ h
  · exact key _ _ h
  · exact key _ _ h.symm
  · exact key _ _ h.symm
  · exact hij rfl
  · exact H.not_eps h.choose_spec
  · exact key _ _ h.symm
  · exact key _ _ h.symm
  · exact H.not_eps' h
  · exact hij rfl

theorem Sep.smul {κ x : UMat G} (hs : Sep t κ x) (w : G) : Sep t κ (sc w x) := by
  unfold Sep; rwa [sc, rat_psh]

/-- Choice of a torus element. -/
theorem exists_sep (hsurj : Function.Surjective red) {m : ℕ} (hm : 0 < m)
    (hexp : ∀ f : F, m • f = 0)
    (h4 : ∀ (c : F) (S : Finset F), (∀ u ∈ S, 8 • u = c) → S.card ≤ 8)
    (hcard : 512 * m < Fintype.card F ^ 3) (t : Fin 3 → G) (κ x : UMat G) :
    ∃ d : Fin 3 → G, Sep t κ (act d x) := by
  classical
  set c : ℕ → Fin 3 → F := fun n i => red (rat κ i - 4 • (n • t) i - 2 • rat x i)
  set B : ℕ → Finset (Fin 3 → F) := fun n =>
    Fintype.piFinset fun i => univ.filter fun u => 8 • u = c n i
  have hB : ∀ n, (B n).card ≤ 512 := fun n => (by
    simp only [B, Fintype.card_piFinset, Fin.prod_univ_three]
    have := fun i => h4 (c n i) (univ.filter fun u => 8 • u = c n i) fun u hu => (mem_filter.1 hu).2
    calc _ ≤ 8 * 8 * 8 := Nat.mul_le_mul (Nat.mul_le_mul (this 0) (this 1)) (this 2))
  have hU : ((range m).biUnion B).card < (univ : Finset (Fin 3 → F)).card := by
    calc _ ≤ ∑ n ∈ range m, (B n).card := card_biUnion_le
      _ ≤ ∑ n ∈ range m, 512 := sum_le_sum fun n _ => hB n
      _ = 512 * m := by simp [mul_comm]
      _ < _ := by simpa using hcard
  obtain ⟨w, -, hu⟩ := exists_mem_notMem_of_card_lt_card hU
  obtain ⟨d, hd⟩ := Classical.axiomOfChoice (fun i => hsurj (w i))
  refine ⟨d, fun n hn => hu (mem_biUnion.2 ⟨n % m, mem_range.2 (Nat.mod_lt _ hm), ?_⟩)⟩
  refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, ?_⟩
  have hmod : red ((n • t) i) = red (((n % m) • t) i) := by
    simp only [Pi.smul_apply, map_nsmul]
    nth_rw 1 [← Nat.div_add_mod n m]
    rw [add_nsmul, mul_nsmul, hexp, smul_zero, zero_add]
  simp only [c]
  rw [← hn i, ← hd i, rat_act]
  have : 4 • (n • t) i + 2 • (4 • d i + rat x i) - 4 • (n • t) i - 2 • rat x i = 8 • d i := by abel
  rw [← map_nsmul, ← this]
  simp only [map_sub, map_add, map_nsmul, hmod]

/-- **Lemma 20(b)**, abstract form. -/
theorem Hyp.exists_family [Finite G] (H : Hyp red neg t e) {κ x : UMat G} (hs : Sep t κ x)
    (W : Finset G) (hW : ∀ w ∈ W, red w = 0)
    (h3 : ∀ w ∈ W, ∀ w' ∈ W, 3 • w = 3 • w' → w = w') :
    ∃ S ⊆ W, W.card ≤ 16 * S.card ∧
      (∀ w ∈ S, ∀ n : ℕ, act (n • t) (sc (3 • w) x) = sc (3 • w) x → n • t = 0) ∧
      ∀ w ∈ S, ∀ w' ∈ S, ∀ i j : Bool × Bool, (w, i) ≠ (w', j) →
        ¬ SameOrb t (quad κ e i (sc (3 • w) x)) (quad κ e j (sc (3 • w') x)) := by
  classical
  set R : G → G → Prop := fun w w' => ∃ i j : Bool × Bool,
    SameOrb t (quad κ e i (sc (3 • w) x)) (quad κ e j (sc (3 • w') x))
  have hred : ∀ w ∈ W, red (3 • w) = 0 := fun w hw => by rw [map_nsmul, hW w hw, smul_zero]
  have huniq : ∀ w ∈ W, ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ i j,
      SameOrb t (quad κ e i (sc (3 • w) x)) (quad κ e j (sc (3 • w₁) x)) →
      SameOrb t (quad κ e i (sc (3 • w) x)) (quad κ e j (sc (3 • w₂) x)) → w₁ = w₂ := by
    intro w _ w₁ h₁ w₂ h₂ i j a b
    obtain ⟨n₁, a⟩ := a.symm
    obtain ⟨n₂, b⟩ := b
    have : SameOrb t (quad κ e j (sc (3 • w₁) x)) (quad κ e j (sc (3 • w₂) x)) := by
      refine ⟨n₂ + n₁, ?_⟩
      rw [← b, ← a, add_nsmul]
      funext a p b
      simp only [act, sh, Pi.add_apply]
      cases a <;> cases b <;> simp [sg] <;> abel
    simp only [sc, quad_psh] at this
    exact h3 _ h₁ _ h₂ (H.sc_inj (hred _ h₁) (hred _ h₂) this)
  obtain ⟨S, hS, hind, hcard⟩ := exists_indep W R 16
    (fun w _ w' _ ⟨i, j, h⟩ => ⟨j, i, h.symm⟩) (fun w hw => by
      set g : (Bool × Bool) × (Bool × Bool) → G := fun q =>
        Classical.epsilon fun w' => w' ∈ W ∧
          SameOrb t (quad κ e q.1 (sc (3 • w) x)) (quad κ e q.2 (sc (3 • w') x))
      calc _ ≤ (univ.image g).card := card_le_card fun w' hw' => by
            obtain ⟨hw', i, j, h⟩ := (mem_filter.1 hw')
            have := Classical.epsilon_spec (p := fun w' => w' ∈ W ∧
              SameOrb t (quad κ e i (sc (3 • w) x)) (quad κ e j (sc (3 • w') x))) ⟨w', hw', h⟩
            exact mem_image.2 ⟨(i, j), mem_univ _, huniq w hw _ this.1 _ hw' i j this.2 h⟩
        _ ≤ (univ : Finset ((Bool × Bool) × (Bool × Bool))).card := card_image_le
        _ = 16 := by simp)
    (fun w _ => ⟨(false, false), (false, false), 0, by
      funext a p b; cases a <;> cases b <;> simp [act, sh, sg]⟩)
  refine ⟨S, hS, hcard, fun w _ n h => H.free h, fun w hw w' hw' i j hne h => ?_⟩
  by_cases hww : w = w'
  · subst hww
    exact H.distinct (hs.smul _) (fun hij => hne (by rw [hij])) h
  · exact hind w hw w' hw' hww ⟨i, j, h⟩

end LayerExclusion.Mod
end
