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

public import FunctionFieldKernel.Layer2.Window
public import FunctionFieldKernel.Layer2.Decomp
public import FunctionFieldKernel.Layer2.Scale

/-!
# The window and the level at one depth

The window at depth `l` is `(∏_v Y_v) × Z`, where `Y_v` is a finite `K_v`-stable set of
cosets in `G_v / K_v` and `Z` is the orbit of `i₀` under the outside parts of the elements
of `Γ`. Elements of a level of depth linear in `l` act innerly on every factor.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerWindow

open Crit Crit.Words

noncomputable section

/-! ### Counting -/

/-- If at most half of the values of the first coordinate satisfy `p`, at most half of `Y`
satisfies `q`. -/
theorem two_mul_card_le {Y B W : Type} [Finite Y] [Finite B] [Finite W] (e : Y ≃ B × W)
    (p : B → Prop) (q : Y → Prop) (hq : ∀ y, q y → p (e y).1)
    (hp : 2 * Nat.card {x // p x} ≤ Nat.card B) : 2 * Nat.card {y // q y} ≤ Nat.card Y :=
  calc 2 * Nat.card {y // q y} ≤ 2 * Nat.card ({x // p x} × W) := by
        gcongr
        refine Nat.card_le_card_of_injective (fun y => (⟨(e y).1, hq y y.2⟩, (e y).2)) ?_
        intro a b hab
        apply Subtype.ext
        apply e.injective
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
        exact Prod.ext hab.1 hab.2
    _ = 2 * Nat.card {x // p x} * Nat.card W := by rw [Nat.card_prod, mul_assoc]
    _ ≤ Nat.card B * Nat.card W := by gcongr
    _ = Nat.card Y := by rw [Nat.card_congr e, Nat.card_prod]

theorem movesHalf_of_fixed {Y : Type} [Fintype Y] [DecidableEq Y] {σ : Equiv.Perm Y}
    (h : 2 * Nat.card {y // σ y = y} ≤ Nat.card Y) : MovesHalf σ := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => σ y = y)
  rw [Finset.card_univ] at this
  unfold MovesHalf
  simp only [ne_eq]
  omega

theorem card_subtype_and {B : Type} (s : Set B) (p : B → Prop) :
    Nat.card {y : s // p y} = {y ∈ s | p y}.ncard :=
  Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun y => y ∈ s) p)

/-! ### Local data -/

/-- The local structure used at one place. -/
structure Loc (G : Type) [Group G] where
  K : ℕ → Subgroup G
  K_anti : Antitone K
  sphere : ℕ → Set (G ⧸ K 0)
  stable : ∀ l, ∀ k ∈ K 0, ∀ y ∈ sphere l, k • y ∈ sphere l
  /-- The growth rate of the spheres. -/
  q : ℕ
  one_lt_q : 1 < q
  card : ∀ l, 1 ≤ l → (sphere l).Finite ∧ q ^ l ≤ (sphere l).ncard
  /-- `K (c l)` fixes the sphere of depth `l`. -/
  c : ℕ
  fix : ∀ l, ∀ g ∈ K (c * l), ∀ y ∈ sphere l, g • y = y
  shallow : G → Prop
  moves : ∀ l, 1 ≤ l → ∀ g, shallow g → 2 * {y ∈ sphere l | g • y = y}.ncard ≤ (sphere l).ncard
  /-- A subgroup normalized by `K m`, of index at most `n` there and containing some
  congruence subgroup, contains `K (e * m)`. -/
  deep : ∀ n : ℕ, ∃ e : ℕ, ∀ m, 1 ≤ m → ∀ H : Subgroup G, (∃ N, K N ≤ H) →
    (∀ x ∈ K m, ∀ h ∈ H, x * h * x⁻¹ ∈ H) → H.relIndex (K m) ≤ n → K (e * m) ≤ H

theorem stable_of_orbit {G : Type} [Group G] {K : Subgroup G} {s : Set (G ⧸ K)} {b : G}
    (hs : s = {y | ∃ k ∈ K, y = ((k * b : G) : G ⧸ K)}) {k : G} (hk : k ∈ K)
    {y : G ⧸ K} (hy : y ∈ s) : k • y ∈ s := by
  subst hs
  obtain ⟨k', hk', rfl⟩ := hy
  exact ⟨k * k', mul_mem hk hk', by rw [mul_assoc]; rfl⟩

/-! ### The fixed data -/

variable {E A Γ V Lev : Type} {G : V → Type} [Group E] [Group A] [Group Γ]
  [∀ v, Group (G v)]

/-- The second factor of the window. -/
def Zs (L : Lyr E A) (D : Decomp A V G) (ι : Γ →* E) : Set L.I :=
  Set.range fun g : Γ => D.cut (L.θ (ι g)) • L.i₀

/-- The data fixed before the depth is chosen. -/
structure Frame (L : Lyr E A) (D : Decomp A V G) (loc : ∀ v, Loc (G v)) (ι : Γ →* E)
    (size : Lev → ℝ) (good : Lev → Set Γ) where
  nonempty : Nonempty V
  hm : Matches L ι
  split : ∀ x, x • L.i₀ = L.i₀ ↔ (∀ v, D.pr v x ∈ (loc v).K 0) ∧ D.cut x • L.i₀ = L.i₀
  pr_mem : ∀ g v, D.pr v (L.θ (ι g)) ∈ (loc v).K 0
  /-- A set of outside elements acting innerly at `i₀`, stable under conjugation by `Γ`. -/
  Kfix : Set A
  inner : Kfix ⊆ L.innerAt L.i₀
  normal : ∀ g, ∀ x ∈ Kfix, (D.cut (L.θ (ι g)))⁻¹ * x * D.cut (L.θ (ι g)) ∈ Kfix
  /-- Deep local elements act innerly at any given point. -/
  cont : ∀ v (y : A), ∃ N, ∀ g ∈ (loc v).K N, D.incl v g ∈ L.innerAt (y • L.i₀)
  /-- The level of depth `n`. -/
  lev : ℕ → Lev
  H : ℕ → Subgroup Γ
  fin : ∀ n, (H n).FiniteIndex
  H_out : ∀ n, ∀ g ∈ H n, D.cut (L.θ (ι g)) ∈ Kfix
  H_in : ∀ n, ∀ g ∈ H n, ∀ v, D.pr v (L.θ (ι g)) ∈ (loc v).K n
  good_spec : ∀ n, ∀ t ∈ good (lev n), t ∈ H n ∧
    ∃ s, t * s = s * t ∧ ∃ v, (loc v).shallow (D.pr v (L.θ (ι s)))
  B : ℝ
  R : ℝ
  R_nonneg : 0 ≤ R
  size_le : ∀ n, size (lev n) ≤ B * R ^ n
  index_le : ∀ n, ((H n).index : ℝ) ≤ B * R ^ n

/-- The elements of depth `c l + a` lie in every subgroup of index at most `n` in a
congruence subgroup fixing the sphere of depth `l`. -/
def Deep (loc : ∀ v, Loc (G v)) (n c a : ℕ) : Prop :=
  ∀ l v, ∃ m, (∀ g ∈ (loc v).K m, ∀ y ∈ (loc v).sphere l, g • y = y) ∧
    ∀ H : Subgroup (G v), (∃ N, (loc v).K N ≤ H) →
      (∀ x ∈ (loc v).K m, ∀ h ∈ H, x * h * x⁻¹ ∈ H) → H.relIndex ((loc v).K m) ≤ n →
      (loc v).K (c * l + a) ≤ H

/-- Common constants at all places. -/
theorem exists_common_deep [Fintype V] (loc : ∀ v, Loc (G v)) (n : ℕ) :
    ∃ c a : ℕ, Deep loc n c a := by
  choose e he using fun v => (loc v).deep n
  let c : V → ℕ := fun v => e v * (loc v).c
  refine ⟨Finset.univ.sup c, Finset.univ.sup e, fun l v =>
    ⟨(loc v).c * l + 1, fun g hg => (loc v).fix l g ((loc v).K_anti (Nat.le_succ _) hg),
      fun H hN hn hi => le_trans ((loc v).K_anti ?_) (he v _ (Nat.le_add_left _ _) H hN hn hi)⟩⟩
  have h1 : e v * (loc v).c * l ≤ Finset.univ.sup c * l :=
    Nat.mul_le_mul_right _ (Finset.le_sup (f := c) (Finset.mem_univ v))
  have h2 := Finset.le_sup (f := e) (Finset.mem_univ v)
  rw [mul_add, mul_one, ← mul_assoc]
  omega

namespace Frame

variable {L : Lyr E A} {D : Decomp A V G} {loc : ∀ v, Loc (G v)} {ι : Γ →* E}
  {size : Lev → ℝ} {good : Lev → Set Γ} (S : Frame L D loc ι size good)

theorem smul_eq_iff (S : Frame L D loc ι size good) (x x' : A) : x' • L.i₀ = x • L.i₀ ↔
    (∀ v, (D.pr v x : G v ⧸ (loc v).K 0) = D.pr v x') ∧
      D.cut x' • L.i₀ = D.cut x • L.i₀ := by
  rw [← inv_smul_eq_iff, ← mul_smul, S.split, map_mul, map_inv, mul_smul, inv_smul_eq_iff]
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]

theorem finite_Zs (S : Frame L D loc ι size good) : Finite (Zs L D ι) := by
  have := S.fin 0
  have : Finite (Γ ⧸ S.H 0) := Subgroup.finite_quotient_of_finiteIndex
  let f : Γ → Zs L D ι := fun g => ⟨_, g, rfl⟩
  refine Finite.of_surjective (fun q : Γ ⧸ S.H 0 => f q.out) ?_
  rintro ⟨_, g, rfl⟩
  refine ⟨(g : Γ ⧸ S.H 0), Subtype.ext ?_⟩
  have hmem : g⁻¹ * (g : Γ ⧸ S.H 0).out ∈ S.H 0 :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Γ ⧸ S.H 0)).symm
  have hfix := Lyr.fix_of_innerAt (S.inner (S.H_out 0 _ hmem))
  simp only [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at hfix
  exact hfix

/-- The window at depth `l`. -/
abbrev Y (loc : ∀ v, Loc (G v)) (L : Lyr E A) (D : Decomp A V G) (ι : Γ →* E) (l : ℕ) :=
  (∀ v, (loc v).sphere l) × Zs L D ι

/-- A representative of a point of `Z`. -/
def zrep (z : Zs L D ι) : Γ := z.2.choose

theorem zrep_spec (z : Zs L D ι) : D.cut (L.θ (ι (zrep z))) • L.i₀ = z := z.2.choose_spec

/-- A representative of a point of the window. -/
def rep {l : ℕ} (y : Y loc L D ι l) : A :=
  D.glue (fun v => (y.1 v).1.out) (L.θ (ι (zrep y.2)))

theorem rep_spec (S : Frame L D loc ι size good) {l : ℕ} (y : Y loc L D ι l) (x : A) :
    rep y • L.i₀ = x • L.i₀ ↔
      (∀ v, (D.pr v x : G v ⧸ (loc v).K 0) = y.1 v) ∧ D.cut x • L.i₀ = y.2 := by
  rw [S.smul_eq_iff, rep, D.cut_glue, zrep_spec y.2]
  refine and_congr (forall_congr' fun v => ?_) eq_comm
  rw [D.pr_glue, QuotientGroup.out_eq']

theorem smul_rep_iff (S : Frame L D loc ι size good) {l : ℕ} (x : A)
    (y y' : Y loc L D ι l) : rep y' • L.i₀ = x • rep y • L.i₀ ↔
      (∀ v, D.pr v x • (y.1 v).1 = y'.1 v) ∧ D.cut x • y.2.1 = y'.2 := by
  rw [← mul_smul, S.rep_spec, rep, map_mul D.cut, D.cut_glue, mul_smul, zrep_spec y.2]
  refine and_congr (forall_congr' fun v => ?_) Iff.rfl
  rw [map_mul, D.pr_glue]
  have : ∀ (g : G v) (c : G v ⧸ (loc v).K 0), ((g * c.out : G v) : G v ⧸ (loc v).K 0) = g • c :=
    fun g c => by conv_rhs => rw [← QuotientGroup.out_eq' c]
                  rfl
  rw [this]

theorem zsmul_mem (g : Γ) (z : Zs L D ι) : D.cut (L.θ (ι g)) • z.1 ∈ Zs L D ι := by
  obtain ⟨_, h, rfl⟩ := z
  exact ⟨g * h, by simp only [map_mul, mul_smul]⟩

/-- The action of `Γ` on the window. -/
def move {l : ℕ} (g : Γ) (y : Y loc L D ι l) : Y loc L D ι l :=
  (fun v => ⟨D.pr v (L.θ (ι g)) • (y.1 v).1, (loc v).stable l _ (S.pr_mem g v) _ (y.1 v).2⟩,
    ⟨D.cut (L.θ (ι g)) • y.2.1, zsmul_mem g y.2⟩)

theorem move_one {l : ℕ} (y : Y loc L D ι l) : S.move 1 y = y :=
  Prod.ext (funext fun v => Subtype.ext (by simp [move])) (Subtype.ext (by simp [move]))

theorem move_mul {l : ℕ} (g h : Γ) (y : Y loc L D ι l) :
    S.move (g * h) y = S.move g (S.move h y) :=
  Prod.ext (funext fun v => Subtype.ext (by simp [move, mul_smul]))
    (Subtype.ext (by simp [move, mul_smul]))

/-- The permutation action of `Γ` on the window. -/
def perm (l : ℕ) : Γ →* Equiv.Perm (Y loc L D ι l) where
  toFun g := ⟨S.move g, S.move g⁻¹, fun y => by rw [← move_mul, inv_mul_cancel, move_one],
    fun y => by rw [← move_mul, mul_inv_cancel, move_one]⟩
  map_one' := Equiv.ext S.move_one
  map_mul' g h := Equiv.ext (S.move_mul g h)

/-- The family of factors over the window. -/
def fam (l : ℕ) : Fam L ι (Y loc L D ι l) where
  rep := rep
  inj y y' h := by
    obtain ⟨h₁, h₂⟩ := (S.rep_spec y' _).1 h.symm
    obtain ⟨h₃, h₄⟩ := (S.rep_spec y _).1 rfl
    exact Prod.ext (funext fun v => Subtype.ext ((h₃ v).symm.trans (h₁ v)))
      (Subtype.ext (h₄.symm.trans h₂))
  perm := S.perm l
  equi g y := (S.smul_rep_iff _ y _).2 ⟨fun _ => rfl, rfl⟩

/-! ### The level -/

variable {c a : ℕ} (hroots : Deep loc (Nat.card (MulAut L.Φ)) c a)

include hroots in
theorem lev_inner {l : ℕ} {g : Γ} (hg : g ∈ S.H (c * l + a)) (y : Y loc L D ι l) :
    L.θ (ι g) ∈ L.innerAt (rep y • L.i₀) := by
  refine D.mem_of_parts _ _ (fun v => ?_) ?_
  · obtain ⟨m, hm, hd⟩ := hroots l v
    have hfix : ∀ h ∈ (loc v).K m, D.incl v h • rep y • L.i₀ = rep y • L.i₀ := fun h hh => by
      refine ((S.smul_rep_iff _ y y).2 ⟨fun w => ?_, ?_⟩).symm
      · by_cases hw : w = v
        · subst hw
          rw [D.pr_incl]
          exact hm h hh _ (y.1 w).2
        · rw [D.pr_incl_ne v w hw, one_smul]
      · rw [D.cut_incl, one_smul]
    refine hd ((L.innerAt (rep y • L.i₀)).comap (D.incl v)) (S.cont v _) (fun x hx h hh => ?_)
      (Lyr.relIndex_innerAt_le _ _ hfix) (S.H_in _ g hg v)
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact Lyr.conj_mem_innerAt_self (hfix x hx) hh
  · have h1 := S.inner (S.normal (zrep y.2) _ (S.H_out _ g hg))
    have h2 := Lyr.conj_mem_innerAt (rep y) h1
    rwa [← D.cut_glue (fun v => (y.1 v).1.out), ← rep, D.conj_cut] at h2

/-! ### Sizes and fixed points -/

include S in
theorem finite_Y [Finite V] {l : ℕ} (hl : 1 ≤ l) : Finite (Y loc L D ι l) :=
  have : ∀ v, Finite ((loc v).sphere l) := fun v => ((loc v).card l hl).1.to_subtype
  have := S.finite_Zs
  inferInstance

/-- The growth rate of the window. -/
def rate [Fintype V] (loc : ∀ v, Loc (G v)) : ℕ := ∏ v, (loc v).q

include S in
theorem one_lt_rate [Fintype V] : 1 < rate loc := by
  obtain ⟨v⟩ := S.nonempty
  exact (loc v).one_lt_q.trans_le (Nat.le_of_dvd
    (Finset.prod_pos fun w _ => (loc w).one_lt_q.le) (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)))

include S in
theorem card_Y [Fintype V] {l : ℕ} (hl : 1 ≤ l) : rate loc ^ l ≤ Nat.card (Y loc L D ι l) := by
  have := S.finite_Zs
  have : Nonempty (Zs L D ι) := ⟨⟨_, 1, rfl⟩⟩
  rw [rate, ← Finset.prod_pow, Nat.card_prod, Nat.card_pi]
  exact (Finset.prod_le_prod fun v _ => ((loc v).card l hl).2).trans
    (Nat.le_mul_of_pos_right _ Nat.card_pos)

theorem movesHalf [Finite V] {l : ℕ} (hl : 1 ≤ l) [Fintype (Y loc L D ι l)]
    [DecidableEq (Y loc L D ι l)] {s : Γ} {v : V}
    (hs : (loc v).shallow (D.pr v (L.θ (ι s)))) : MovesHalf (S.perm l s) := by
  classical
  have : ∀ v, Finite ((loc v).sphere l) := fun v => ((loc v).card l hl).1.to_subtype
  have := S.finite_Zs
  refine movesHalf_of_fixed ?_
  let e : Y loc L D ι l ≃ (loc v).sphere l ×
      ((∀ u : {u // u ≠ v}, (loc u).sphere l) × Zs L D ι) :=
    ((Equiv.piSplitAt v fun u => (loc u).sphere l).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _)
  refine two_mul_card_le e (fun y => D.pr v (L.θ (ι s)) • y.1 = y.1) _
    (fun y hy => congrArg (fun y : Y loc L D ι l => (y.1 v).1) hy) ?_
  rw [card_subtype_and _ fun y => D.pr v (L.θ (ι s)) • y = y]
  exact (loc v).moves l hl _ hs

include hroots in
/-- **The window at depth `l`.** -/
theorem hasWindow [Fintype V] {l : ℕ} (hl : 1 ≤ l) {n P : ℝ} (hn : n ≤ (rate loc : ℝ) ^ l)
    (hP : S.B * S.R ^ (c * l + a) ≤ P) :
    HasWindow L.Φ n P (good (S.lev (c * l + a))) := by
  classical
  have := S.finite_Y hl
  have := Fintype.ofFinite (Y loc L D ι l)
  refine ⟨Y loc L D ι l, inferInstance, inferInstance, (S.fam l).window S.hm, ?_, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card]; exact hn.trans (by exact_mod_cast S.card_Y hl)
  · exact (Nat.cast_le.2 ((S.fam l).card_range_le _ (S.fin _) fun _ hg => S.lev_inner hroots hg)).trans
      ((S.index_le _).trans hP)
  · intro t ht
    obtain ⟨hH, s, hts, v, hs⟩ := S.good_spec _ t ht
    exact (S.fam l).mem_caught S.hm (S.lev_inner hroots hH) hts (S.movesHalf hl hs)

theorem hasFamily [Fintype V] (S : Frame L D loc ι size good) : HasFamily L.Φ size good := by
  have := finite_mulAut L.Φ
  obtain ⟨c, a, hroots⟩ := exists_common_deep loc (Nat.card (MulAut L.Φ))
  have hr : (1 : ℝ) < rate loc := by exact_mod_cast S.one_lt_rate
  have hR := S.R_nonneg
  have key : ∀ j, S.B * S.R ^ (c * (j + 1) + a) = S.B * S.R ^ (c + a) * (S.R ^ c) ^ j :=
    fun j => by ring
  refine ⟨fun j => S.lev (c * (j + 1) + a), rate loc, S.R ^ c, S.B * S.R ^ (c + a), hr,
    pow_nonneg hR _, fun j => ⟨(S.size_le _).trans (key j).le, ?_⟩⟩
  exact S.hasWindow hroots (Nat.le_add_left 1 j)
    (pow_le_pow_right₀ hr.le (Nat.le_succ j)) (key j).le

/-- **Section 10, second half, in abstract form.** -/
theorem false [Fintype V] (hcrit : NoCover size good) (S : Frame L D loc ι size good) :
    False := not_hasFamily hcrit L.nonab S.hasFamily

end Frame

end

end LayerWindow
