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

public import SuperApproximation.Multiscale.Regular
public import SuperApproximation.Multiscale.Setup
public import SuperApproximation.Multiscale.Entropy
public import SuperApproximation.Multiscale.OneScale

/-!
# Growth from the coordinates of small degree

`exists_good`: after discarding a set `J` of coordinates of small weight, some large `B ⊆ X` is
spread in every other coordinate. `sum_le_ent`: the entropy of a word evaluated on independent
uniform elements of a regular set is at least the sum of lower bounds for the entropies of its
coordinates given the earlier coordinates. `smallDeg` combines them.
-/

@[expose] public section

set_option linter.all false

namespace Expansion

open Finset
open Real (exp log)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

variable {n : ℕ} {G : Fin n → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

/-! ### Discarding bad coordinates -/

/-- The elements whose `i`-th coordinate lies in `H i` for every `i ∈ J`. -/
def boxSub (J : Finset (Fin n)) (H : ∀ i, Subgroup (G i)) : Subgroup (∀ i, G i) where
  carrier := {x | ∀ i ∈ J, x i ∈ H i}
  mul_mem' hx hy i hi := (H i).mul_mem (hx i hi) (hy i hi)
  one_mem' i _ := (H i).one_mem
  inv_mem' hx i hi := (H i).inv_mem (hx i hi)

theorem card_boxSub_le {L : ℕ} (J : Finset (Fin n)) (H : ∀ i, Subgroup (G i))
    (hH : ∀ i ∈ J, exp (lg G i / L) ≤ (H i).index) :
    #(elts (boxSub J H)) * exp (wt G J / L) ≤ Fintype.card (∀ i, G i) := by
  have hsub : elts (boxSub J H) ⊆ Fintype.piFinset fun i => if i ∈ J then elts (H i) else univ :=
    fun x hx => Fintype.mem_piFinset.2 fun i => by
      split_ifs with hi
      · exact mem_elts.2 (mem_elts.1 hx i hi)
      · exact mem_univ _
  have e : exp (wt G J / L) = ∏ i, if i ∈ J then exp (lg G i / L) else 1 := by
    rw [prod_ite_mem, univ_inter, ← Real.exp_sum, wt, sum_div]
  rw [e, Fintype.card_pi, Nat.cast_prod]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card hsub))
    (prod_nonneg fun i _ => by split_ifs <;> positivity)).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by split_ifs <;> positivity) fun i _ => ?_
  split_ifs with hi
  · have hc : (#(elts (H i)) : ℝ) * (H i).index = Fintype.card (G i) := by
      rw [card_elts, ← Nat.card_eq_fintype_card]; exact_mod_cast (H i).card_mul_index
    rw [← hc]
    exact mul_le_mul_of_nonneg_left (hH i hi) (Nat.cast_nonneg _)
  · simp

/-- The image of `B` in the `i`-th factor is spread. -/
def GoodAt (β : ℝ) (B : Finset (∀ i, G i)) (i : Fin n) : Prop :=
  Spread (push B fun x => x i) {H | H ≠ ⊤} (exp (-(β * lg G i)))

theorem wt_bad_le {L : ℕ} {ε δ β : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hβε : 2 * β ≤ ε / L)
    {X B : Finset (∀ i, G i)} (hX : X.Nonempty) (hnc : NoConc X ε δ) (hBX : B ⊆ X)
    {J : Finset (Fin n)} {H : ∀ i, Subgroup (G i)} {g : ∀ i, G i}
    (hH : ∀ i ∈ J, exp (lg G i / L) ≤ (H i).index)
    (hcos : ∀ x ∈ B, g⁻¹ * x ∈ boxSub J H) (hcard : exp (-(β * wt G J)) * #X ≤ #B) :
    β * wt G J ≤ δ * wt G univ := by
  have h1 := (card_div_le_cm hBX hcos).trans
    (hnc.le hε hδ (div_nonneg (wt_nonneg G J) (Nat.cast_nonneg _)) (card_boxSub_le J H hH) g)
  rw [log_card_pi] at h1
  have h2 := (le_div_iff₀ (Nat.cast_pos.2 hX.card_pos)).2 hcard
  have h3 := Real.exp_le_exp.1 (h2.trans h1)
  have h4 := mul_le_mul_of_nonneg_right hβε (wt_nonneg G J)
  have e : -ε * (wt G J / L) = -(ε / L * wt G J) := by ring
  rw [e] at h3
  linarith

theorem exists_good {L : ℕ} {ε δ β : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hβε : 2 * β ≤ ε / L)
    (hidx : ∀ i (H : Subgroup (G i)), H ≠ ⊤ → exp (lg G i / L) ≤ H.index)
    {X : Finset (∀ i, G i)} (hX : X.Nonempty) (hnc : NoConc X ε δ) :
    ∃ B ⊆ X, B.Nonempty ∧ ∃ J : Finset (Fin n), β * wt G J ≤ δ * wt G univ ∧
      ∀ i, i ∉ J → GoodAt β B i := by
  suffices key : ∀ k (J : Finset (Fin n)) (B : Finset (∀ i, G i)) (H : ∀ i, Subgroup (G i))
      (g : ∀ i, G i), #Jᶜ = k → B ⊆ X → B.Nonempty → (∀ i ∈ J, H i ≠ ⊤) →
      (∀ x ∈ B, g⁻¹ * x ∈ boxSub J H) → exp (-(β * wt G J)) * #X ≤ #B →
      ∃ B ⊆ X, B.Nonempty ∧ ∃ J : Finset (Fin n), β * wt G J ≤ δ * wt G univ ∧
        ∀ i, i ∉ J → GoodAt β B i from
    key _ ∅ X (fun _ => ⊤) 1 rfl subset_rfl hX (by simp) (fun _ _ i hi => by simp at hi)
      (by simp [wt])
  intro k
  induction k with
  | zero =>
    intro J B H g hk hBX hB hH hcos hcard
    refine ⟨B, hBX, hB, J, wt_bad_le hε hδ hβε hX hnc hBX (fun i hi => hidx i _ (hH i hi))
      hcos hcard, fun i hi => ?_⟩
    rw [card_eq_zero] at hk
    exact absurd (hk ▸ mem_compl.2 hi) (notMem_empty _)
  | succ k ih =>
    intro J B H g hk hBX hB hH hcos hcard
    by_cases hgood : ∀ i, i ∉ J → GoodAt β B i
    · exact ⟨B, hBX, hB, J, wt_bad_le hε hδ hβε hX hnc hBX (fun i hi => hidx i _ (hH i hi))
        hcos hcard, hgood⟩
    unfold GoodAt Spread at hgood
    push Not at hgood
    obtain ⟨i, hi, K, hK, c, hc⟩ := hgood
    classical
    set B' := {x ∈ B | c⁻¹ * x i ∈ K} with hB'
    have hB'X : B' ⊆ B := filter_subset _ _
    rw [cm, mass_push] at hc
    have hsum : (∑ a ∈ B, bit (c⁻¹ * a i ∈ K)) = #B' := by
      rw [hB', card_filter, Nat.cast_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : c⁻¹ * a i ∈ K <;> simp [h, bit]
    rw [hsum, lt_div_iff₀ (Nat.cast_pos.2 hB.card_pos)] at hc
    have hB'ne : B'.Nonempty := card_pos.1 (Nat.cast_pos.1
      ((mul_pos (Real.exp_pos _) (Nat.cast_pos.2 hB.card_pos)).trans hc))
    refine ih (insert i J) B' (Function.update H i K) (Function.update g i c) ?_
      (hB'X.trans hBX) hB'ne ?_ ?_ ?_
    · rw [compl_insert, card_erase_of_mem (mem_compl.2 hi), hk]; rfl
    · intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hi)]; exact hH l hl
    · intro x hx l hl
      rcases mem_insert.1 hl with rfl | hl
      · simpa using (mem_filter.1 hx).2
      · have hne := ne_of_mem_of_not_mem hl hi
        simpa [Function.update_of_ne hne] using hcos x (hB'X hx) l hl
    · rw [wt_insert G hi]
      calc _ = exp (-(β * lg G i)) * (exp (-(β * wt G J)) * #X) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le).trans hc.le

/-! ### Entropy along the coordinates -/

/-- The chain rule along the coordinates. -/
theorem info_eq_sum {α : Type*} {Ω : Finset α} (z : α → ∀ i, G i) {x : α} (hx : x ∈ Ω) :
    info Ω z x = ∑ i : Fin n, cinfo Ω (fun y => pre i (z y)) (fun y => z y i) x := by
  have key : ∀ k ≤ n, info Ω (fun y => pre k (z y)) x = ∑ i : Fin n,
      if (i : ℕ) < k then cinfo Ω (fun y => pre i (z y)) (fun y => z y i) x else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [info_eq_zero (fun a _ b _ => by rw [pre_zero, pre_zero]) hx]; simp
    | succ k ih =>
      intro hk
      set i : Fin n := ⟨k, hk⟩
      rw [info_chain (f := fun y => pre i (z y)) (g := fun y => z y i)
        (fun a _ b _ => pre_succ_eq_iff i _ _) hx, ih (Nat.le_of_succ_le hk)]
      have : ∀ l : Fin n, (if (l : ℕ) < k + 1 then
          cinfo Ω (fun y => pre l (z y)) (fun y => z y l) x else 0) =
          (if (l : ℕ) < k then cinfo Ω (fun y => pre l (z y)) (fun y => z y l) x else 0) +
          if l = i then cinfo Ω (fun y => pre i (z y)) (fun y => z y i) x else 0 := fun l => by
        by_cases hl : l = i
        · subst hl; simp [i]
        · have : (l : ℕ) ≠ k := fun h => hl (Fin.ext h)
          have : (l : ℕ) < k + 1 ↔ (l : ℕ) < k := by omega
          simp [hl, this]
      rw [sum_congr rfl fun l _ => this l, sum_add_distrib, sum_ite_eq' univ i]
      simp
  simpa [pre_of_le le_rfl] using key n le_rfl

theorem eval_apply (w : Wd (∀ i, G i)) (v : ℕ → ∀ i, G i) (i : Fin n) :
    w.eval v i = (w.map fun x => x i).eval fun j => v j i :=
  (Wd.eval_map (Pi.evalMonoidHom G i) v w).symm

theorem pre_eval (w : Wd (∀ i, G i)) {v v' : ℕ → ∀ i, G i} (k : ℕ)
    (h : ∀ j ∈ w.vars, pre k (v j) = pre k (v' j)) : pre k (w.eval v) = pre k (w.eval v') := by
  let φ : (∀ i, G i) →* (∀ i, G i) := ⟨⟨pre k, by funext i; simp [pre]⟩, pre_mul k⟩
  change φ (w.eval v) = φ (w.eval v')
  rw [← Wd.eval_map, ← Wd.eval_map]
  exact Wd.eval_congr _ (by rw [Wd.vars_map]; exact h)

variable {A : Finset (∀ i, G i)} {N : ℕ}

theorem mem_box_const {v : Fin N → ∀ i, G i} : v ∈ box (fun _ => A) N ↔ ∀ j, v j ∈ A :=
  Fintype.mem_piFinset

theorem fibOf_pre (k : ℕ) (v : Fin N → ∀ i, G i) :
    fibOf (box (fun _ => A) N) (fun w j => pre k (w j)) v = box (fun j => fib A k (rd v j)) N := by
  ext w
  rw [mem_fibOf, mem_box_const, box, Fintype.mem_piFinset, funext_iff, ← forall_and]
  simp only [rd_coe, mem_fib]

theorem Regular.card_fib_succ {D : Fin n → ℕ} (hR : Regular A D) (i : Fin n) :
    ∃ M, 0 < M ∧ ∀ x ∈ A, #(fib A (i + 1) x) = M := by
  have key : ∀ k ≤ n, ∃ M, 0 < M ∧ ∀ x ∈ A, #(fib A k x) = M := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      refine ⟨1, one_pos, fun x hx => card_eq_one.2 ⟨x, ?_⟩⟩
      ext y; simp only [mem_fib, pre_of_le le_rfl, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
    | of_succ k hk ih =>
      obtain ⟨M, hM, h⟩ := ih
      rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · exact ⟨1, one_pos, by simp⟩
      refine ⟨D ⟨k, hk⟩ * M, Nat.mul_pos ?_ hM, fun x hx => ?_⟩
      · rw [← hR _ x₀ hx₀]; exact card_pos.2 ⟨_, self_mem_kids _ hx₀⟩
      · rw [card_fib_eq ⟨k, hk⟩ h, hR _ x hx]
  exact key _ i.2

theorem mean_fib_kids {D : Fin n → ℕ} (hR : Regular A D) (i : Fin n) {x : ∀ i, G i}
    (hx : x ∈ A) (F : G i → ℝ) : mean (fib A i x) (fun y => F (y i)) = mean (kids A i x) F := by
  obtain ⟨M, hM, h⟩ := hR.card_fib_succ i
  refine mean_comp_of_fibers (Ω := fib A i x) (T := kids A i x) (φ := fun y => y i) hM
    (fun y hy => mem_image_of_mem _ hy) (fun c hc => ?_) F
  obtain ⟨y, hy, hyp, rfl⟩ := mem_kids.1 hc
  rw [← h y hy]
  congr 1
  ext z
  simp only [mem_filter, mem_fib, pre_succ_eq_iff, hyp, and_assoc]

/-- The law of the `i`-th coordinate of a word given the earlier coordinates. -/
theorem prob_fib_pre {D : Fin n → ℕ} (hR : Regular A D) (w : Wd (∀ i, G i))
    (hnd : w.vars.Nodup) (hlt : ∀ j ∈ w.vars, j < N)
    (i : Fin n) {v : Fin N → ∀ i, G i} (hv : v ∈ box (fun _ => A) N) :
    prob (fibOf (box (fun _ => A) N) (fun u j => pre i (u j)) v) (fun u => w.eval (rd u) i) =
      (w.map fun x => x i).law fun j => kids A i (rd v j) := by
  funext c
  rw [prob, fibOf_pre]
  have hmem : ∀ j < N, rd v j ∈ A := mem_box.1 hv
  have hne : ∀ j < N, (fib A i (rd v j)).Nonempty := fun j hj =>
    ⟨_, mem_fib.2 ⟨hmem j hj, rfl⟩⟩
  rw [Wd.mean_eval hne w hnd hlt fun u => bit (u i = c)]
  have hlaw : ∀ w : Wd (∀ i, G i), (∀ j ∈ w.vars, j < N) → ∀ F : G i → ℝ,
      ∑ u, w.law (fun j => fib A i (rd v j)) u * F (u i) =
        ∑ b, (w.map fun x => x i).law (fun j => kids A i (rd v j)) b * F b := by
    intro w
    induction w with
    | var j =>
      intro hj F
      simp only [Wd.law, Wd.map, sum_unif_mul]
      exact mean_fib_kids hR i (hmem j (hj j (by simp [Wd.vars]))) F
    | cst a => intro _ F; simp only [Wd.law, Wd.map, sum_pt_mul]
    | mul a b iha ihb =>
      intro hj F
      simp only [Wd.law, Wd.map, sum_avg_mul, Pi.mul_apply]
      rw [← iha (fun j h => hj j (by simp [Wd.vars, h])) fun p =>
        ∑ q, (b.map fun x => x i).law (fun j => kids A i (rd v j)) q * F (p * q)]
      exact sum_congr rfl fun u _ => congrArg _
        (ihb (fun j h => hj j (by simp [Wd.vars, h])) fun q => F (u i * q))
    | inv a ih =>
      intro hj F
      have e1 : ∀ (μ : (∀ i, G i) → ℝ), ∑ u, flp μ u * F (u i) = ∑ u, μ u * F (u i)⁻¹ :=
        fun μ => by rw [← sum_inv']; simp [flp]
      have e2 : ∀ (μ : G i → ℝ), ∑ u, flp μ u * F u = ∑ u, μ u * F u⁻¹ :=
        fun μ => by rw [← sum_inv']; simp [flp]
      simp only [Wd.law, Wd.map, e1, e2]
      exact ih hj fun q => F q⁻¹
  rw [hlaw w hlt fun b => bit (b = c)]
  have := sum_pt_mul c ((w.map fun x => x i).law fun j => kids A i (rd v j))
  rw [← this]
  refine sum_congr rfl fun b _ => ?_
  rw [pt, mul_comm]

/-- The entropy of a word is at least the sum of bounds for its coordinates. -/
theorem sum_le_ent {D : Fin n → ℕ} (hR : Regular A D) (hA : A.Nonempty) (w : Wd (∀ i, G i))
    (hnd : w.vars.Nodup) (hlt : ∀ j ∈ w.vars, j < N) (e : Fin n → ℝ)
    (he : ∀ i, e i ≤ mean (box (fun _ => A) N) fun v =>
      -log (nsq ((w.map fun x => x i).law fun j => kids A i (rd v j)))) :
    ∑ i, e i ≤ ent (box (fun _ => A) N) fun v => w.eval (rd v) := by
  rw [ent, mean_congr fun v hv => info_eq_sum _ hv, mean_sum]
  refine sum_le_sum fun i _ => (he i).trans ?_
  refine le_trans ?_ (mean_cinfo_mono (h := fun u j => pre i (u j)) _ fun v _ u _ h =>
    pre_eval w i fun j hj => by
      have := hlt j hj
      rw [rd, rd, dite_eq_left this, dite_eq_left this]; exact congrFun h _)
  rw [mean_cinfo]
  refine mean_mono fun v hv => ?_
  rw [← prob_fib_pre hR w hnd hlt i hv]
  exact neg_log_nsq_le_ent ⟨v, self_mem_fibOf hv⟩ _

/-! ### The bound -/

/-- The conclusion of `oneScale`. -/
def OneScaleAt (L m : ℕ) (δ₀ β γ d₀ l₀ : ℝ) : Prop :=
  ∀ (G : Type) [Fintype G] [Group G] [DecidableEq G], Shared.VarjuHyp G L m δ₀ →
    l₀ ≤ log (Fintype.card G) → ∀ (D : ℕ) (S : ℕ → Finset G), (∀ j, #(S j) = D) →
    d₀ ≤ log D → log D ≤ (1 - 1 / (3 * L)) * log (Fintype.card G) →
    ∀ {α : Type} [One α] {B : Finset α}, B.Nonempty → ∀ φ : α → G,
    Spread (push B φ) {H | H ≠ ⊤} (exp (-(β * log (Fintype.card G)))) →
    (1 + γ) * log D ≤ mean (box (fun _ => B) (2 ^ (m + 1))) fun y =>
      -log (nsq ((four (fun j => φ (rd y j)) (m + 1)).law S))

theorem Regular.pos {D : Fin n → ℕ} (hR : Regular A D) (hA : A.Nonempty) (i : Fin n) :
    0 < D i := by
  obtain ⟨x, hx⟩ := hA
  rw [← hR i x hx]; exact card_pos.2 ⟨_, self_mem_kids _ hx⟩

theorem Regular.log_card {D : Fin n → ℕ} (hR : Regular A D) (hA : A.Nonempty) :
    log #A = ∑ i, log (D i) := by
  rw [hR.card_eq hA, Nat.cast_prod, Real.log_prod]
  exact fun i _ => Nat.cast_ne_zero.2 (hR.pos hA i).ne'

theorem Regular.log_le {D : Fin n → ℕ} (hR : Regular A D) (hA : A.Nonempty) (i : Fin n) :
    log (D i) ≤ lg G i :=
  Real.log_le_log (Nat.cast_pos.2 (hR.pos hA i)) (Nat.cast_le.2 (by
    obtain ⟨x, hx⟩ := hA; rw [← hR i x hx]; exact card_le_univ _))

/-- **Growth from small degrees.** -/
theorem smallDeg {L m : ℕ} {δ₀ β γ d₀ l₀ : ℝ} (hO : OneScaleAt L m δ₀ β γ d₀ l₀)
    (hγ : 0 ≤ γ) (hG : ∀ i, Shared.VarjuHyp (G i) L m δ₀) (hl : ∀ i, l₀ ≤ lg G i)
    {X B : Finset (∀ i, G i)} (hAX : A ⊆ X) (hA : A.Nonempty) (hBX : B ⊆ X) (hB : B.Nonempty)
    {D : Fin n → ℕ} (hR : Regular A D) (hD : ∀ i, D i = 1 ∨ d₀ ≤ log (D i))
    {I J : Finset (Fin n)} (hI : ∀ i, i ∉ I → log (D i) ≤ (1 - 1 / (3 * L)) * lg G i)
    (hJ : ∀ i, i ∉ J → GoodAt β B i) :
    log #A + γ * ((∑ i ∈ Iᶜ, log (D i)) - wt G J) ≤ log #(bfin X (8 * 2 ^ (m + 1))) := by
  set K := m + 1 with hK
  set Ω := box (fun _ => A) (4 * 2 ^ K) with hΩ
  set Y := box (fun _ => B) (2 ^ K) with hY
  have hΩne : Ω.Nonempty := box_nonempty fun _ _ => hA
  have hYne : Y.Nonempty := box_nonempty fun _ _ => hB
  obtain ⟨a₀, ha₀⟩ := hA
  let S : (i : Fin n) → (Fin (4 * 2 ^ K) → ∀ i, G i) → ℕ → Finset (G i) := fun i v j =>
    if j < 4 * 2 ^ K then kids A i (rd v j) else kids A i a₀
  have hS : ∀ i, ∀ v ∈ Ω, ∀ j, #(S i v j) = D i := fun i v hv j => by
    simp only [S]; split_ifs with hj
    exacts [hR i _ (mem_box.1 hv j hj), hR i _ ha₀]
  have hnd : ∀ y : ℕ → ∀ i, G i, (four y K).vars.Nodup := fun y => by
    rw [vars_four]; exact List.nodup_range'
  have hlt : ∀ y : ℕ → ∀ i, G i, ∀ j ∈ (four y K).vars, j < 4 * 2 ^ K := fun y j hj => by
    rw [vars_four, List.mem_range'_1] at hj; omega
  let E : Fin n → (Fin (2 ^ K) → ∀ i, G i) → ℝ := fun i y => mean Ω fun v =>
    -log (nsq ((four (fun j => rd y j i) K).law (S i v)))
  have hE : ∀ y ∈ Y, ∑ i, E i y ≤ log #(bfin X (8 * 2 ^ K)) := fun y hy => by
    refine (sum_le_ent hR ⟨a₀, ha₀⟩ (four (rd y) K) (hnd _) (hlt _) _ fun i => ?_).trans
      (ent_le_log_card hΩne fun v hv => mem_bfin.2 (Calculus.wordBall_mono subset_rfl
        (len_four _ K) (Wd.eval_mem _ (fun j hj => hAX (mem_box.1 hv j (hlt _ j hj)))
          (allC_four K fun j hj => hBX (mem_box.1 hy j hj)))))
    refine le_of_eq (mean_congr fun v _ => ?_)
    rw [map_four, Wd.law_congr (S := fun j => kids A i (rd v j)) (T := S i v) _ fun j hj => ?_]
    rw [vars_four, List.mem_range'_1] at hj
    simp only [S, ite_eq_left (show j < 4 * 2 ^ K by omega)]
  obtain ⟨y, hy, hle⟩ := exists_mean_le hYne fun y => ∑ i, E i y
  refine le_trans ?_ (hle.trans (hE y hy))
  rw [mean_sum]
  have hbase : ∀ i, log (D i) ≤ mean Y (E i) := fun i => le_mean_const hYne fun y _ =>
    le_mean_const hΩne fun v hv => le_ent_four (hR.pos ⟨a₀, ha₀⟩ i) (hS i v hv) _ _
  have hgain : ∀ i, log (D i) + γ * ((if i ∈ Iᶜ then log (D i) else 0) -
      if i ∈ J then lg G i else 0) ≤ mean Y (E i) := fun i => by
    have h0 := hbase i
    have h1 := hR.log_le ⟨a₀, ha₀⟩ i
    have h2 := Real.log_natCast_nonneg (D i)
    have h3 := lg_nonneg G i
    by_cases hJ' : i ∈ J
    · rw [ite_eq_left hJ']
      split_ifs <;> nlinarith
    rw [ite_eq_right hJ', sub_zero]
    split_ifs with hI'
    swap
    · rwa [mul_zero, add_zero]
    rcases hD i with hD1 | hD1
    · rw [hD1] at h0 ⊢; simpa using h0
    have := hO (G i) (hG i) (hl i) (D i)
    rw [mean_comm]
    calc _ ≤ mean Ω fun v => mean Y fun y =>
          -log (nsq ((four (fun j => rd y j i) K).law (S i v))) :=
          le_mean_const hΩne fun v hv => by
            have := this (S i v) (hS i v hv) hD1 (hI i (mem_compl.1 hI')) hB
              (fun x => x i) (hJ i hJ')
            linarith
      _ = _ := rfl
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => hgain i)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_ite_mem, sum_ite_mem, univ_inter,
    univ_inter, hR.log_card ⟨a₀, ha₀⟩, wt]

end

end Expansion
