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

public import TernaryKernel.Decay.Core
public import TernaryKernel.Decay.Loc

/-! # Decay of matrix coefficients for a `p`-adic plane with shears -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Dc

open scoped RealInnerProductSpace
open Finset

noncomputable section

/-- A finite orbit gives a finite invariant sum. -/
theorem exists_finset_fix {V E : Type*} [AddCommGroup V] [AddCommGroup E] [Module ℝ E]
    (act : V → E →ₗ[ℝ] E) (h0 : ∀ x, act 0 x = x) (hadd : ∀ s t x, act (s + t) x = act s (act t x))
    (L : AddSubgroup V) (x : E) (S : Finset V)
    (hS : ∀ s ∈ L, ∃ t ∈ S, act s x = act t x) :
    ∃ T : Finset V, T.Nonempty ∧ (∀ t ∈ T, t ∈ L) ∧
      ∀ s ∈ L, act s (∑ t ∈ T, act t x) = ∑ t ∈ T, act t x := by
  classical
  have hfin : ((fun s ↦ act s x) '' (L : Set V)).Finite :=
    (S.finite_toSet.image fun t ↦ act t x).subset fun _ ⟨s, hs, e⟩ ↦ by
      obtain ⟨t, ht, e'⟩ := hS s hs; exact ⟨t, ht, e'.symm.trans e⟩
  set O := hfin.toFinset
  have hO : ∀ e, e ∈ O ↔ ∃ s ∈ L, act s x = e := fun e ↦ by simp [O]
  have hrep : ∀ e ∈ O, ∃ s ∈ L, act s x = e := fun e he ↦ (hO e).1 he
  choose! r hrL hr using hrep
  have hinj : Set.InjOn r O := fun a ha b hb e ↦ by rw [← hr a ha, ← hr b hb, e]
  have hsum : ∑ t ∈ O.image r, act t x = ∑ e ∈ O, e := by
    rw [sum_image hinj]; exact sum_congr rfl hr
  refine ⟨O.image r, ⟨r x, mem_image_of_mem _ ((hO x).2 ⟨0, zero_mem _, h0 x⟩)⟩,
    fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 ht; exact hrL e he
  rw [hsum, map_sum]
  refine sum_nbij' (act s) (act (-s)) (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e _ ↦ ?_)
    (fun e _ ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨t, ht, rfl⟩ := (hO e).1 he; exact (hO _).2 ⟨s + t, add_mem hs ht, hadd _ _ _⟩
  · obtain ⟨t, ht, rfl⟩ := (hO e).1 he
    exact (hO _).2 ⟨-s + t, add_mem (neg_mem hs) ht, hadd _ _ _⟩
  · rw [← hadd, neg_add_cancel, h0]
  · rw [← hadd, add_neg_cancel, h0]

namespace Loc

variable {F : Type*} [Field F] (K : Loc F)

/-- `p^{-i} O × p^{-j} O`. -/
def box (i j : ℤ) : AddSubgroup (F × F) := (K.ball i).prod (K.ball j)

variable {K}

theorem mem_box {i j : ℤ} {v : F × F} : v ∈ K.box i j ↔ v.1 ∈ K.ball i ∧ v.2 ∈ K.ball j :=
  Iff.rfl

theorem box_mono {i j i' j' : ℤ} (h : i ≤ i') (h' : j ≤ j') : K.box i j ≤ K.box i' j' :=
  fun _ hv ↦ ⟨ball_mono h hv.1, ball_mono h' hv.2⟩

theorem box_sup {i j i' j' a b : ℤ} (h1 : i ≤ a ∧ j ≤ b) (h2 : i' ≤ a ∧ j' ≤ b)
    (ha : a = i ∨ a = i') (hb : b = j ∨ b = j') : K.box i j ⊔ K.box i' j' = K.box a b := by
  refine le_antisymm (sup_le (box_mono h1.1 h1.2) (box_mono h2.1 h2.2)) ?_
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  rw [show (u, w) = (u, 0) + (0, w) by simp]
  refine add_mem ?_ ?_
  · rcases ha with rfl | rfl
    · exact AddSubgroup.mem_sup_left ⟨hu, zero_mem _⟩
    · exact AddSubgroup.mem_sup_right ⟨hu, zero_mem _⟩
  · rcases hb with rfl | rfl
    · exact AddSubgroup.mem_sup_left ⟨zero_mem _, hw⟩
    · exact AddSubgroup.mem_sup_right ⟨zero_mem _, hw⟩

theorem box_le_of {i j : ℤ} {L : AddSubgroup (F × F)} (h1 : ∀ u ∈ K.ball i, (u, 0) ∈ L)
    (h2 : ∀ w ∈ K.ball j, (0, w) ∈ L) : K.box i j ≤ L := by
  rintro ⟨u, w⟩ ⟨hu, hw⟩
  rw [show (u, w) = (u, 0) + (0, w) by simp]
  exact add_mem (h1 u hu) (h2 w hw)

/-- Finitely many representatives of `ball i` modulo `ball j`. -/
theorem exists_reps (i j : ℤ) : ∃ S : Finset F, ∀ x ∈ K.ball i, ∃ t ∈ S, x - t ∈ K.ball j := by
  classical
  refine ⟨(range (K.p ^ (i - j).toNat)).image fun m : ℕ ↦
    (m : F) * K.pw (-(j + ((i - j).toNat : ℕ))), fun x hx ↦ ?_⟩
  obtain ⟨m, hm, h⟩ := exists_near (K := K) (i := j) (i - j).toNat (ball_mono (by omega) hx)
  exact ⟨_, mem_image_of_mem _ (mem_range.2 hm), h⟩

end Loc

/-- `(a, b) ↦ (a, b + s a)`. -/
def sh₀ {F : Type*} [Field F] (s : F) : F × F →+ F × F where
  toFun v := (v.1, v.2 + s * v.1)
  map_zero' := by simp
  map_add' v w := by ext <;> simp; ring

/-- `(a, b) ↦ (a + s b, b)`. -/
def sh₁ {F : Type*} [Field F] (s : F) : F × F →+ F × F where
  toFun v := (v.1 + s * v.2, v.2)
  map_zero' := by simp
  map_add' v w := by ext <;> simp; ring

/-- `(a, b) ↦ (α a, β b)`. -/
def sc {F : Type*} [Field F] (α β : F) : F × F →+ F × F where
  toFun v := (α * v.1, β * v.2)
  map_zero' := by simp
  map_add' v w := by ext <;> simp [mul_add]

@[simp] theorem sh₀_apply {F : Type*} [Field F] (s : F) (v : F × F) :
    sh₀ s v = (v.1, v.2 + s * v.1) := rfl
@[simp] theorem sh₁_apply {F : Type*} [Field F] (s : F) (v : F × F) :
    sh₁ s v = (v.1 + s * v.2, v.2) := rfl
@[simp] theorem sc_apply {F : Type*} [Field F] (α β : F) (v : F × F) :
    sc α β v = (α * v.1, β * v.2) := rfl

/-- A plane in `G` with two families of shears and dilations. -/
structure Shears {F : Type*} [Field F] (K : Loc F) (G : Type*) [Group G] where
  v : Multiplicative (F × F) →* G
  s₀ : F → G
  s₁ : F → G
  d : ℕ → G
  h₀ : ∀ s w, s₀ s * v (.ofAdd w) = v (.ofAdd (sh₀ s w)) * s₀ s
  h₁ : ∀ s w, s₁ s * v (.ofAdd w) = v (.ofAdd (sh₁ s w)) * s₁ s
  hd : ∀ J w, d J * v (.ofAdd w) = v (.ofAdd (sc (K.pw (-J)) (K.pw J) w)) * d J

namespace Loc

variable {F : Type*} [Field F] {K : Loc F}

theorem map_sh₀_box {s : F} (hs : s ∈ K.O) (i : ℤ) : (K.box i i).map (sh₀ (s : F)) = K.box i i := by
  refine le_antisymm ?_ fun v hv ↦ ⟨sh₀ (-s) v, ⟨hv.1, add_mem hv.2 (mul_mem_ball (neg_mem hs)
    hv.1)⟩, by ext <;> simp⟩
  rintro _ ⟨v, hv, rfl⟩; exact ⟨hv.1, add_mem hv.2 (mul_mem_ball hs hv.1)⟩

theorem map_sh₁_box {s : F} (hs : s ∈ K.O) (i : ℤ) : (K.box i i).map (sh₁ (s : F)) = K.box i i := by
  refine le_antisymm ?_ fun v hv ↦ ⟨sh₁ (-s) v, ⟨add_mem hv.1 (mul_mem_ball (neg_mem hs)
    hv.2), hv.2⟩, by ext <;> simp⟩
  rintro _ ⟨v, hv, rfl⟩; exact ⟨add_mem hv.1 (mul_mem_ball hs hv.2), hv.2⟩

theorem map_sc_box (a b i j : ℤ) :
    (K.box i j).map (sc (K.pw (-a)) (K.pw (-b))) = K.box (i + a) (j + b) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_box]; simp only [sc_apply, pw_mul_mem_ball, add_neg_cancel_right]
    exact hw
  · intro hv
    refine ⟨(K.pw a * v.1, K.pw b * v.2), ⟨pw_mul_mem_ball.2 hv.1, pw_mul_mem_ball.2 hv.2⟩, ?_⟩
    ext <;> simp [← mul_assoc, ← pw_add, pw_zero]

/-- The difference of two distinct shears below `p^J`. -/
theorem exists_diff {J s t : ℕ} (hs : s < K.p ^ J) (ht : t < K.p ^ J) (hst : s ≠ t)
    {i j : ℤ} (hij : j + J ≤ i + 1) {w : F} (hw : w ∈ K.ball j) :
    ∃ u ∈ K.ball i, (s : F) * u - t * u = w := by
  obtain ⟨c, hc, e⟩ := exists_inv (K := K) (J := J) (δ := (s : ℤ) - t) (by omega) (by omega)
  refine ⟨c * (K.pw (1 - J) * w), mul_mem_ball hc (pw_mul_mem_ball.2 (ball_mono (by omega) hw)),
    ?_⟩
  push_cast at e
  rw [← sub_mul, ← mul_assoc, mul_comm _ c, e, ← mul_assoc, ← pw_add,
    show (J : ℤ) - 1 + (1 - J) = 0 by ring, pw_zero, one_mul]

theorem sep₀ {J s t : ℕ} (hs : s < K.p ^ J) (ht : t < K.p ^ J) (hst : s ≠ t)
    {i j k : ℤ} (hij : k + J ≤ i + 1) (hk : k ≤ i) :
    K.box k k ≤ (K.box i j).map (sh₀ (s : F)) ⊔ (K.box i j).map (sh₀ (t : F)) := by
  refine box_le_of (fun u hu ↦ ?_) fun w hw ↦ ?_
  · have hu' := ball_mono hk hu
    have h1 : (u, (s : F) * u) ∈ (K.box i j).map (sh₀ (s : F)) ⊔ (K.box i j).map (sh₀ (t : F)) :=
      AddSubgroup.mem_sup_left ⟨(u, 0), ⟨hu', zero_mem _⟩, by simp⟩
    obtain ⟨u', hu'', e⟩ := exists_diff hs ht hst hij (mul_mem_ball (natCast_mem K.O s) hu)
    have h2 : ((0 : F), (s : F) * u) ∈ (K.box i j).map (sh₀ (s : F)) ⊔ (K.box i j).map (sh₀ (t : F)) := by
      rw [← e, show ((0 : F), (s : F) * u' - t * u') = sh₀ (s : F) (u', 0) - sh₀ (t : F) (u', 0)
        by simp]
      exact sub_mem (AddSubgroup.mem_sup_left ⟨_, ⟨hu'', zero_mem _⟩, rfl⟩)
        (AddSubgroup.mem_sup_right ⟨_, ⟨hu'', zero_mem _⟩, rfl⟩)
    simpa using sub_mem h1 h2
  · obtain ⟨u', hu'', rfl⟩ := exists_diff hs ht hst hij hw
    rw [show ((0 : F), (s : F) * u' - t * u') = sh₀ (s : F) (u', 0) - sh₀ (t : F) (u', 0) by simp]
    exact sub_mem (AddSubgroup.mem_sup_left ⟨_, ⟨hu'', zero_mem _⟩, rfl⟩)
      (AddSubgroup.mem_sup_right ⟨_, ⟨hu'', zero_mem _⟩, rfl⟩)

theorem sep₁ {J s t : ℕ} (hs : s < K.p ^ J) (ht : t < K.p ^ J) (hst : s ≠ t)
    {i j k : ℤ} (hij : k + J ≤ j + 1) (hk : k ≤ j) :
    K.box k k ≤ (K.box i j).map (sh₁ (s : F)) ⊔ (K.box i j).map (sh₁ (t : F)) := by
  have key : ∀ w ∈ K.ball k,
      (w, (0 : F)) ∈ (K.box i j).map (sh₁ (s : F)) ⊔ (K.box i j).map (sh₁ (t : F)) := by
    intro w hw
    obtain ⟨u', hu'', rfl⟩ := exists_diff hs ht hst hij hw
    rw [show ((s : F) * u' - t * u', (0 : F)) = sh₁ (s : F) (0, u') - sh₁ (t : F) (0, u') by simp]
    exact sub_mem (AddSubgroup.mem_sup_left ⟨_, ⟨zero_mem _, hu''⟩, rfl⟩)
      (AddSubgroup.mem_sup_right ⟨_, ⟨zero_mem _, hu''⟩, rfl⟩)
  refine box_le_of key fun u hu ↦ ?_
  have h1 : ((s : F) * u, u) ∈ (K.box i j).map (sh₁ (s : F)) ⊔ (K.box i j).map (sh₁ (t : F)) :=
    AddSubgroup.mem_sup_left ⟨(0, u), ⟨zero_mem _, ball_mono hk hu⟩, by simp⟩
  simpa using sub_mem h1 (key _ (mul_mem_ball (natCast_mem K.O s) hu))

end Loc

namespace Shears

open Loc Avg

variable {F G E : Type*} [Field F] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Loc F} (S : Shears K G) (ρ : Rep G E)

/-- Translation by `w`. -/
def tr (w : F × F) : E →ₗ[ℝ] E := ρ.act (S.v (.ofAdd w))

theorem tr_zero (x : E) : S.tr ρ 0 x = x := by rw [tr, ofAdd_zero, map_one, ρ.act_one]

theorem tr_add (s t : F × F) (x : E) : S.tr ρ (s + t) x = S.tr ρ s (S.tr ρ t x) := by
  rw [tr, ofAdd_add, map_mul, ρ.act_mul]; rfl

/-- Every vector is fixed by some box. -/
def Smooth : Prop := ∀ x, ∃ i : ℤ, ∀ w ∈ K.box i i, S.tr ρ w x = x

variable {S ρ}

/-- Averages over bounded subgroups of the plane. -/
def avg (hS : S.Smooth ρ) : Avg (F × F) E where
  act := S.tr ρ
  act_zero := S.tr_zero ρ
  act_add := S.tr_add ρ
  inner_act w := ρ.inner_act _
  Ok L := ∃ i : ℤ, L ≤ K.box i i
  ok_sup L M := fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ⟨max i j, sup_le (hi.trans (box_mono (by omega) (by omega)))
    (hj.trans (box_mono (by omega) (by omega)))⟩
  fin L := fun ⟨i, hi⟩ x ↦ by
    obtain ⟨j, hj⟩ := hS x
    obtain ⟨R, hR⟩ := exists_reps (K := K) i j
    refine exists_finset_fix (S.tr ρ) (S.tr_zero ρ) (S.tr_add ρ) L x (R ×ˢ R) fun s hs ↦ ?_
    obtain ⟨a, ha, ha'⟩ := hR _ (hi hs).1
    obtain ⟨b, hb, hb'⟩ := hR _ (hi hs).2
    refine ⟨(a, b), mem_product.2 ⟨ha, hb⟩, ?_⟩
    conv_lhs => rw [← add_sub_cancel (a, b) s]
    rw [tr_add, hj _ ⟨ha', hb'⟩]

variable (hS : S.Smooth ρ)

theorem ok_box (i j : ℤ) : (avg hS).Ok (K.box i j) :=
  ⟨max i j, box_mono (le_max_left _ _) (le_max_right _ _)⟩

theorem inter {g : G} {φ : F × F →+ F × F} (h : ∀ w, g * S.v (.ofAdd w) = S.v (.ofAdd (φ w)) * g) :
    (avg hS).Inter (ρ.act g) φ := fun w x ↦ by
  change ρ.act g (ρ.act _ x) = ρ.act _ (ρ.act g x)
  rw [← ρ.act_mul, ← ρ.act_mul, h]

/-- The fan of shears `(a, b) ↦ (a, b + s a)`. -/
def fan₀ (o : ℤ) (J : ℕ) (hJ : 0 < J) : Fan (avg hS) (Fin (K.p ^ J)) where
  Q n := K.box (o + n) (o + n)
  B n := K.box (o + n + J) (o + n)
  okQ _ := ok_box hS _ _
  okB _ := ok_box hS _ _
  mono n := box_mono (by push_cast; omega) (by push_cast; omega)
  le n := box_mono (by omega) le_rfl
  f s := ρ.act (S.s₀ (s : ℕ))
  φ s := sh₀ (s : ℕ)
  inter s := inter hS (S.h₀ _)
  iso s := ρ.inner_act _
  okC s n := ⟨o + n + J, (AddSubgroup.map_mono (box_mono le_rfl (by omega))).trans
    (map_sh₀_box (natCast_mem K.O (s : ℕ)) _).le⟩
  mapQ s n := map_sh₀_box (natCast_mem K.O _) _
  sep s t n hst := sep₀ (i := o + n + J) (j := o + n) (k := o + (n + 1 : ℕ)) s.2 t.2 (fun e ↦ hst (Fin.ext e)) (by push_cast; omega)
    (by push_cast; omega)

/-- The fan of shears `(a, b) ↦ (a + s b, b)`. -/
def fan₁ (o : ℤ) (J : ℕ) : Fan (avg hS) (Fin (K.p ^ J)) where
  Q n := K.box (o + n) (o + n)
  B n := K.box (o + n) (o + n + J + 1)
  okQ _ := ok_box hS _ _
  okB _ := ok_box hS _ _
  mono n := box_mono (by push_cast; omega) (by push_cast; omega)
  le n := box_mono le_rfl (by omega)
  f s := ρ.act (S.s₁ (s : ℕ))
  φ s := sh₁ (s : ℕ)
  inter s := inter hS (S.h₁ _)
  iso s := ρ.inner_act _
  okC s n := ⟨o + n + J + 1, (AddSubgroup.map_mono (box_mono (by omega) le_rfl)).trans
    (map_sh₁_box (natCast_mem K.O (s : ℕ)) _).le⟩
  mapQ s n := map_sh₁_box (natCast_mem K.O _) _
  sep s t n hst := sep₁ (i := o + n) (j := o + n + J + 1) (k := o + (n + 1 : ℕ)) s.2 t.2 (fun e ↦ hst (Fin.ext e)) (by push_cast; omega)
    (by push_cast; omega)

/-- The averages of `y` over large boxes tend to zero. -/
def NoAtom (y : E) : Prop := ∀ ε > 0, ∃ i : ℤ, ‖(avg hS).pr (K.box i i) y‖ ≤ ε

theorem act_pr_d (J : ℕ) (i j i' j' : ℤ) (hi : i + J = i') (hj : j - J = j') (x : E) :
    ρ.act (S.d J) ((avg hS).pr (K.box i j) x) = (avg hS).pr (K.box i' j') (ρ.act (S.d J) x) := by
  refine (inter hS (S.hd J)).pr' (ok_box hS i j) ?_ x
  have := map_sc_box (K := K) J (-J) i j
  rw [neg_neg] at this
  rw [this, hi, ← hj, sub_eq_add_neg]

theorem sq_pr_le_of_le {L M : AddSubgroup (F × F)} (hL : (avg hS).Ok L) (hM : (avg hS).Ok M)
    (h : L ≤ M) (x : E) : ‖(avg hS).pr M x‖ ^ 2 ≤ ‖(avg hS).pr L x‖ ^ 2 := by
  rw [← pr_pr_of_le hL hM h]; exact sq_pr_le hM _

theorem norm_pr_le {L : AddSubgroup (F × F)} (hL : (avg hS).Ok L) (x : E) :
    ‖(avg hS).pr L x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sq_pr_le hL x)

/-- One-sided decay bound. -/
theorem inner_le (o : ℤ) (J : ℕ) (hJ : 0 < J) (x y : E)
    (hx : (avg hS).Fix (K.box o o) x) (hy : (avg hS).Fix (K.box o o) y)
    (hx' : ∀ s < K.p ^ J, ρ.act (S.s₁ s) x = x) (hy' : ∀ s < K.p ^ J, ρ.act (S.s₀ s) y = y)
    (h0 : NoAtom hS y) {l : ℝ} (hl : 0 < l) (hlJ : l ^ 2 * (K.p : ℝ) ^ J = 1) :
    ⟪ρ.act (S.d J) x, y⟫ ≤ l * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let C : ℕ → AddSubgroup (F × F) := fun n ↦ K.box (o + n + J) (o + n)
  let D : ℕ → AddSubgroup (F × F) := fun n ↦ K.box (o + n + J) (o + n + 1)
  have hC : ∀ n, (avg hS).Ok (C n) := fun n ↦ ok_box hS _ _
  have hD : ∀ n, (avg hS).Ok (D n) := fun n ↦ ok_box hS _ _
  have hY := (fan₀ hS o J hJ).sum_le y (fun s ↦ hy' s s.2)
  have hX := (fan₁ hS o J).sum_le x (fun s ↦ hx' s s.2)
  have eY : ∀ n, (fan₀ hS o J hJ).B n ⊔ (fan₀ hS o J hJ).Q (n + 1) = D n := fun n ↦
    box_sup (i := o + n + J) (j := o + n) (i' := o + (n + 1 : ℕ)) (j' := o + (n + 1 : ℕ))
      (a := o + n + J) (b := o + n + 1)
      (by omega) (by push_cast; omega) (Or.inl rfl) (Or.inr (by push_cast; ring))
  have eX : ∀ n, (fan₁ hS o J).B n ⊔ (fan₁ hS o J).Q (n + 1) =
      K.box (o + n + 1) (o + n + J + 1) := fun n ↦
    box_sup (i := o + n) (j := o + n + J + 1) (i' := o + (n + 1 : ℕ)) (j' := o + (n + 1 : ℕ))
      (by omega) (by push_cast; omega) (Or.inr (by push_cast; ring)) (Or.inl rfl)
  have eX' : ∀ n, (avg hS).cmp (D n) (C (n + 1)) (ρ.act (S.d J) x) =
      ρ.act (S.d J) ((avg hS).cmp ((fan₁ hS o J).B n)
        ((fan₁ hS o J).B n ⊔ (fan₁ hS o J).Q (n + 1)) x) := fun n ↦ by
    rw [eX, Avg.cmp, Avg.cmp, map_sub]
    congr 1
    · exact (act_pr_d hS J _ _ _ _ rfl (by ring) x).symm
    · exact (act_pr_d hS J _ _ _ _ (by push_cast; ring) (by push_cast; ring) x).symm
  simp only [eY, Fintype.card_fin, Nat.cast_pow] at hY
  simp only [Fintype.card_fin, Nat.cast_pow] at hX
  replace hX : ∀ N, (K.p : ℝ) ^ J *
      ∑ n ∈ range N, ‖(avg hS).cmp (D n) (C (n + 1)) (ρ.act (S.d J) x)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    fun N ↦ by
      rw [sum_congr rfl fun n _ ↦ congrArg (· ^ 2) ((congrArg norm (eX' n)).trans
        (ρ.norm_act _ _))]
      exact hX N
  have hstart : ⟪ρ.act (S.d J) x, y⟫ =
      ⟪(avg hS).pr (C 0) (ρ.act (S.d J) x), (avg hS).pr (C 0) y⟫ := by
    have h1 : (avg hS).Fix (K.box (o + J) (o - J)) (ρ.act (S.d J) x) := by
      have := act_pr_d hS J o o _ _ rfl rfl x
      rw [pr_of_fix hx] at this
      rw [this]; exact fix_pr (ok_box hS _ _) _
    have e : K.box o o ⊔ K.box (o + J) (o - J) = C 0 :=
      box_sup (a := o + (0 : ℕ) + J) (b := o + (0 : ℕ)) (by simp) (by simp) (Or.inr (by simp))
        (Or.inl (by simp))
    rw [inner_pr_right (hC 0) (fix_pr (hC 0) _), ← pr_pr_eq (ok_box hS o o)
      (ok_box hS (o + J) (o - J)) e, pr_of_fix h1, inner_pr_left (ok_box hS o o) _ hy]
  rw [hstart]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := h0 (ε / (‖x‖ + 1)) (by positivity)
  set N := (i - o).toNat
  have key := stair_le C D hC hD (fun n ↦ box_mono le_rfl (by omega))
    (fun n ↦ box_mono (by push_cast; omega) (by push_cast; omega)) (ρ.act (S.d J) x) y hl N
  have a1 := sq_pr_le (hC 0) (ρ.act (S.d J) x)
  rw [ρ.norm_act] at a1
  have a2 := sq_pr_le (hC 0) y
  have hY' := hY N
  have hX' := hX N
  change _ * ∑ n ∈ range N, ‖(avg hS).cmp (C n) (D n) y‖ ^ 2 ≤ _ at hY'
  have a3 : ((∑ n ∈ range N, ‖(avg hS).cmp (C n) (D n) y‖ ^ 2) +
      ∑ n ∈ range N, ‖(avg hS).cmp (D n) (C (n + 1)) (ρ.act (S.d J) x)‖ ^ 2) / l ≤
      l * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    rw [div_le_iff₀ hl, show l * (‖x‖ ^ 2 + ‖y‖ ^ 2) * l = l ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) by ring]
    have := mul_le_mul_of_nonneg_left (add_le_add hX' hY') (sq_nonneg l)
    rw [← mul_add, ← mul_assoc, hlJ, one_mul] at this
    linarith
  have a4 : ⟪(avg hS).pr (C N) (ρ.act (S.d J) x), (avg hS).pr (C N) y⟫ ≤ ε := by
    refine (real_inner_le_norm _ _).trans ?_
    have b1 : ‖(avg hS).pr (C N) (ρ.act (S.d J) x)‖ ≤ ‖x‖ :=
      (norm_pr_le hS (hC N) _).trans (ρ.norm_act _ _).le
    have b2 : ‖(avg hS).pr (C N) y‖ ≤ ε / (‖x‖ + 1) :=
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sq_pr_le_of_le hS (ok_box hS i i) (hC N)
        (box_mono (by omega) (by omega)) y)).trans hi
    refine (mul_le_mul b1 b2 (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith [mul_le_mul_of_nonneg_left a1 hl.le, mul_le_mul_of_nonneg_left a2 hl.le]

theorem NoAtom.neg {y : E} (h : NoAtom hS y) : NoAtom hS (-y) := fun ε hε ↦ by
  obtain ⟨i, hi⟩ := h ε hε
  refine ⟨i, ?_⟩
  have hL := ok_box hS i i
  have : (avg hS).pr (K.box i i) (-y) = -(avg hS).pr (K.box i i) y :=
    IsPr.eq ⟨fun t ht ↦ by rw [map_neg, fix_pr hL y t ht], by
      rw [neg_sub_neg, ← neg_sub]; exact neg_mem (isPr hL y).2⟩
  rwa [this, norm_neg]

/-- **Decay.** If `x` and `y` are fixed by the box of level `o` and by the shears with
parameters `< p^J`, the coefficient at the dilation `d J` is at most
`p^{-J/2} (‖x‖² + ‖y‖²)`. -/
theorem abs_inner_le (o : ℤ) (J : ℕ) (x y : E)
    (hx : (avg hS).Fix (K.box o o) x) (hy : (avg hS).Fix (K.box o o) y)
    (hx' : ∀ s < K.p ^ J, ρ.act (S.s₁ s) x = x) (hy' : ∀ s < K.p ^ J, ρ.act (S.s₀ s) y = y)
    (h0 : NoAtom hS y) :
    |⟪ρ.act (S.d J) x, y⟫| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / √((K.p : ℝ) ^ J) := by
  have hp : (0 : ℝ) < (K.p : ℝ) ^ J := pow_pos (by exact_mod_cast K.prime.pos) _
  have hl : 0 < (√((K.p : ℝ) ^ J))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hp)
  have hlJ : (√((K.p : ℝ) ^ J))⁻¹ ^ 2 * (K.p : ℝ) ^ J = 1 := by
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp only [pow_zero, Real.sqrt_one, div_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [ρ.norm_act]; nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
  rw [div_eq_inv_mul, abs_le]
  refine ⟨?_, inner_le hS o J hJ x y hx hy hx' hy' h0 hl hlJ⟩
  have := inner_le hS o J hJ x (-y) hx (fun t ht ↦ by rw [map_neg, hy t ht]) hx'
    (fun s hs ↦ by rw [map_neg, hy' s hs]) (NoAtom.neg hS h0) hl hlJ
  rw [inner_neg_right, norm_neg] at this
  linarith

end Shears

end

end ShellLib.Dc
