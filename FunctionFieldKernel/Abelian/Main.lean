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

public import FunctionFieldKernel.Abelian.Extend
public import FunctionFieldKernel.Abelian.Exist
public import FunctionFieldKernel.Abelian.Scale
public import FunctionFieldKernel.Abelian.Criterion
public import FunctionFieldKernel.CharTests.Family

/-!
# Proposition 19 in abstract form

Given windows at finitely many places and a supply of good elements satisfying
Proposition 17, the kernel of the extension has no nontrivial continuous character.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace AbelianLayer

open Real Filter Module
open scoped Topology

/-! ### From the criterion to caught sets -/

section Caught

variable {Γ V L : Type} [Group Γ] [MulAction Γ V]

/-- For large `X`, no normal subgroup of index at most `exp (ε X)` catches every good
element of a level with logarithm at most `ε X`. -/
theorem NoCover.no_caught {M : Crit.Model Γ V} {logSize : L → ℝ} {good : L → Set Γ}
    (hcrit : NoCover M logSize good) {l : ℕ} (hl : l.Prime) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℝ in atTop, ∀ (lev : L) (H : Subgroup Γ),
      logSize lev ≤ ε * X → H.Normal → H.FiniteIndex → (H.index : ℝ) ≤ exp (ε * X) →
      ¬ good lev ⊆ CharTests.caught l H (kk 1 X) := by
  obtain ⟨ε, hε, h⟩ := hcrit 1 _ _ one_pos
    (zero_le_one.trans (CharTests.one_le_sizeConst hl)) (CharTests.decayConst_pos hl)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with X hX hX0 lev H hlev hN hF hidx hcov
  have hk : 1 ≤ Crit.width ((kk 1 X : ℝ) ^ 2) := by
    rw [width_sq]; exact Nat.one_le_ceil_iff.2 (by positivity)
  obtain ⟨m, t, hm, ht, hc⟩ := CharTests.exists_family hl H hk
  rw [width_sq] at hc
  exact hX lev H m t hlev hN hF hidx (le_trans (by exact_mod_cast hm) hidx) ht (hcov.trans hc)

end Caught

/-! ### The dense image of `Γ` -/

variable {X : Ext} {l : ℕ}

/-- `j : Γ →* E` maps into `θ⁻¹(Kc)` and approximates the kernel. -/
structure Dense {Γ : Type} [Group Γ] (X : Ext) (Kc : Subgroup X.A) (j : Γ →* X.E) : Prop where
  mem : ∀ g, X.θ (j g) ∈ Kc
  dense : ∀ c ∈ X.C, c ∈ closure (Set.range j)

/-- An open subgroup of `Kc` of finite index, normalized by `Kc`. -/
structure Level (X : Ext) (Kc B : Subgroup X.A) : Prop where
  le : B ≤ Kc
  isOpen : IsOpen (B.comap X.θ : Set X.E)
  norm : ∀ k ∈ Kc, ∀ b ∈ B, k * b * k⁻¹ ∈ B
  fin : B.relIndex Kc ≠ 0

/-- The preimage of `B` in `Γ`. -/
def pre {Γ : Type} [Group Γ] (j : Γ →* X.E) (B : Subgroup X.A) : Subgroup Γ :=
  (B.comap X.θ).comap j

theorem Level.norm' {Kc B : Subgroup X.A} (hB : Level X Kc B) {k b : X.A} (hk : k ∈ Kc)
    (hb : b ∈ B) : k⁻¹ * b * k ∈ B := by
  simpa using hB.norm _ (Kc.inv_mem hk) b hb

theorem Level.conj {Kc B : Subgroup X.A} (hB : Level X Kc B) {e x : X.E} (he : X.θ e ∈ Kc)
    (hx : x ∈ B.comap X.θ) : e * x * e⁻¹ ∈ B.comap X.θ := by
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hB.norm _ he _ hx

section Dense

variable {Γ : Type} [Group Γ] {Kc B : Subgroup X.A} {j : Γ →* X.E}

theorem Level.normal (hB : Level X Kc B) (D : Dense X Kc j) : (pre j B).Normal :=
  ⟨fun x hx g => by
    change j (g * x * g⁻¹) ∈ B.comap X.θ
    rw [map_mul, map_mul, map_inv]; exact hB.conj (D.mem g) hx⟩

theorem Level.index_le (hB : Level X Kc B) (D : Dense X Kc j) :
    (pre j B).FiniteIndex ∧ (pre j B).index ≤ B.relIndex Kc := by
  have hle : (X.θ.comp j).range ≤ Kc := by rintro _ ⟨g, rfl⟩; exact D.mem g
  rw [pre, Subgroup.comap_comap]
  refine ⟨⟨?_⟩, ?_⟩ <;> rw [Subgroup.index_comap]
  · exact mt (Subgroup.relIndex_eq_zero_of_le_right hle) hB.fin
  · exact Subgroup.relIndex_le_of_le_right hle hB.fin

variable [Fact l.Prime]

/-- An element displacing `k` dimensions of a space of characters extending over `B` is
wide for the preimage of `B` in `Γ`. -/
theorem wide_of_dispRank (hB : Level X Kc B) (D : Dense X Kc j)
    {Y : Submodule (ZMod l) (W X l)} [FiniteDimensional (ZMod l) Y]
    (hY : Stable (repA X l) Kc Y) (hext : Y ≤ extSub l B) {k : ℕ} {s : Γ}
    (hk : k ≤ dispRank (repA X l) Y (X.θ (j s))) : CharTests.Wide l (pre j B) k s := by
  have := hB.normal D
  rw [← dispRank_inv hY (D.mem s), ← map_inv] at hk
  obtain ⟨y, hy, hon⟩ := exists_surjective_of_le_dispRank hk
  choose φ hφ using fun i => (hext (hy i) : ∃ φ, IsExt B (y i).1 φ)
  have hc : ∀ i, CharTests.IsChar (B.comap X.θ) (φ i) := fun i x hx z hz => (hφ i).mul x z hx hz
  have hcΓ : ∀ i, CharTests.IsChar (pre j B) fun t => φ i (j t) := fun i x hx z hz => by
    simp only [map_mul]; exact hc i _ hx _ hz
  refine ⟨_, hcΓ, fun v => ?_⟩
  obtain ⟨c, hv⟩ := hon v
  choose O hO hOφ using fun i => (hφ i).cont
  let s' := j s
  let U : Set X.E := {r | (c : X.E)⁻¹ * r ∈ B.comap X.θ ∧ ∀ i, (c : X.E)⁻¹ * r ∈ O i ∧
    s' * ((c : X.E)⁻¹ * r) * s'⁻¹ ∈ O i}
  have hU : IsOpen U := by
    have h1 : IsOpen {r : X.E | (c : X.E)⁻¹ * r ∈ B.comap X.θ} :=
      hB.isOpen.preimage (continuous_const.mul continuous_id)
    have h2 : ∀ i, IsOpen {r : X.E | (c : X.E)⁻¹ * r ∈ O i ∧
        s' * ((c : X.E)⁻¹ * r) * s'⁻¹ ∈ O i} := fun i =>
      ((hO i).preimage (continuous_const.mul continuous_id)).inter
        ((hO i).preimage (show Continuous fun r : X.E => s' * ((c : X.E)⁻¹ * r) * s'⁻¹ by
          fun_prop))
    convert h1.inter (isOpen_iInter_of_finite h2) using 1
    ext r; simp [U]
  obtain ⟨_, ⟨hoB, ho⟩, t, rfl⟩ := mem_closure_iff.1 (D.dense c c.2) U hU (by simp [U])
  have hcB : (c : X.E) ∈ B.comap X.θ := θ_C_mem B c
  have htB : j t ∈ B.comap X.θ := by simpa using mul_mem hcB hoB
  have hs := D.mem s
  refine ⟨t, htB, fun i => ?_⟩
  have e1 : φ i (j t) = φ i c := by
    rw [show j t = c * ((c : X.E)⁻¹ * j t) by group, hc i _ hcB _ hoB,
      hOφ i _ (ho i).1 hoB, add_zero]
  have e2 : φ i (s' * j t * s'⁻¹) = φ i (s' * c * s'⁻¹) := by
    rw [show s' * j t * s'⁻¹ = s' * c * s'⁻¹ * (s' * ((c : X.E)⁻¹ * j t) * s'⁻¹) by group,
      hc i _ (hB.conj hs hcB) _ (hB.conj hs hoB), hOφ i _ (ho i).2 (hB.conj hs hoB), add_zero]
  rw [← congrFun hv i]
  change φ i (j (CharTests.comm s t)) = (y i).1 (X.cj s' c) - (y i).1 c
  rw [show j (CharTests.comm s t) = CharTests.comm s' (j t) by
      simp [CharTests.comm, s'], CharTests.comm,
    hc i _ (hB.conj hs htB) _ (inv_mem htB), (hc i).inv htB, e1, e2, sub_eq_add_neg,
    (hφ i).eq]
  rw [← (hφ i).eq (X.cj s' c)]; rfl

end Dense

/-! ### Windows at finitely many places -/

/-- One place of the window argument. -/
structure Site (X : Ext) (Kc : Subgroup X.A) where
  H : Type
  [grp : Group H]
  L : Loc H
  ι : H →* X.A
  R : Subgroup X.A
  amb : Amb L ι Kc R
  /-- Every open subgroup of `E` has image containing some congruence subgroup. -/
  smooth : ∀ O : Subgroup X.E, IsOpen (O : Set X.E) → ∃ m, ∀ g ∈ L.C m, ι g ∈ O.map X.θ
  c : ℕ
  M : ℕ
  shal : X.A → Prop
  gen : ∀ s, shal s → Seed.Generates L ι Kc c M s

attribute [instance] Site.grp

namespace Site

variable {Kc : Subgroup X.A} (T : Site X Kc)

/-- `b ∈ ι(C m) (B ⊓ R)`. -/
def Deep (B : Subgroup X.A) (m : ℕ) (b : X.A) : Prop :=
  ∃ h ∈ T.L.C m, ∃ u ∈ B ⊓ T.R, b = T.ι h * u

theorem conj_mem {B : Subgroup X.A} (hB : Level X Kc B) {m n : ℕ} (hm : 1 ≤ m)
    (hBm : ∀ g ∈ T.L.C m, T.ι g ∈ B) {k : X.A} (hk : k ∈ Kc) {g : T.H} (hg : g ∈ T.L.ball n)
    {b : X.A} (hb : T.Deep B (m + 2 * n) b) : (k * T.ι g)⁻¹ * b * (k * T.ι g) ∈ B := by
  obtain ⟨h, hh, u, hu, rfl⟩ := hb
  obtain ⟨k₁, hk₁, r, hr, rfl⟩ := T.amb.split k hk
  have hg' := T.L.ball_mul n k₁ hk₁ g hg
  have e : T.ι k₁ * r * T.ι g = T.ι (k₁ * g) * r := by
    rw [mul_assoc, ← (T.amb.comm r hr g).eq, map_mul, mul_assoc]
  rw [e]
  set g' := k₁ * g
  have h1 := hBm _ (T.L.inter m n hm g' hg' h hh)
  have e1 : (T.ι g' * r)⁻¹ * (T.ι h * u) * (T.ι g' * r) =
      r⁻¹ * (T.ι (g'⁻¹ * h * g') * u) * r := by
    have : u * T.ι g' = T.ι g' * u := (T.amb.comm u hu.2 g').eq.symm
    calc _ = r⁻¹ * ((T.ι g')⁻¹ * T.ι h * (u * T.ι g')) * r := by group
      _ = _ := by rw [this]; simp only [map_mul, map_inv]; group
  rw [e1]
  exact hB.norm' (T.amb.le hr) (mul_mem h1 hu.1)

variable [Fact l.Prime]

theorem isSmooth : T.L.Smooth (repA X l) T.ι := fun y => by
  obtain ⟨O, hO, -, hfix⟩ := exists_open_fix y
  obtain ⟨m, hm⟩ := T.smooth O hO
  refine ⟨m, fun g hg => ?_⟩
  obtain ⟨e, he, heg⟩ := hm g hg
  rw [← heg]; exact hfix e he

/-- The seed attached to a moved character extending over `B`. -/
noncomputable def seed {B : Subgroup X.A} (hB : Level X Kc B) {m : ℕ} (hm : 1 ≤ m)
    (hBm : ∀ g ∈ T.L.C m, T.ι g ∈ B) {w : W X l} (hw : w ∉ inv (repA X l) T.ι)
    (hfix : B ≤ stab (repA X l) w) : Seed T.L (repA X l) T.ι T.R :=
  have hfin : (B ⊓ T.R).relIndex T.R ≠ 0 := by
    rw [Subgroup.inf_relIndex_right]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right T.amb.le) hB.fin
  have : Finite (T.R ⧸ (B ⊓ T.R).subgroupOf T.R) := Nat.finite_of_card_ne_zero hfin
  have := Fintype.ofFinite (T.R ⧸ (B ⊓ T.R).subgroupOf T.R)
  { w := w, moved := hw, m₀ := m, pos := hm, fix := fun g hg => hfix (hBm g hg)
    U := B ⊓ T.R, U_le := inf_le_right
    U_norm := fun r hr u hu => ⟨hB.norm' (T.amb.le hr) hu.1,
      T.R.mul_mem (T.R.mul_mem (T.R.inv_mem hr) hu.2) hr⟩
    U_fix := fun u hu => hfix hu.1
    reps := open Classical in
      Finset.univ.image fun q : T.R ⧸ (B ⊓ T.R).subgroupOf T.R => (q.out : X.A)
    reps_mem := by
      classical
      intro t ht
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
      exact q.out.2
    reps_cover := by
      classical
      intro r hr
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨r, hr⟩)), ?_⟩
      exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)) }

end Site

/-! ### Proposition 19 -/

/-- A family of levels of linear growth in the radius `n`. -/
structure Levels {Γ L : Type} [Group Γ] {κ : Type} (X : Ext) (Kc : Subgroup X.A)
    (j : Γ →* X.E) (T : κ → Site X Kc) (B : Subgroup X.A) (m : κ → ℕ)
    (logSize : L → ℝ) (good : L → Set Γ) where
  Vk : ℕ → Subgroup X.A
  lev : ℕ → L
  level : ∀ n, Level X Kc (Vk n)
  deep : ∀ n i, ∀ b ∈ Vk n, (T i).Deep B (m i + 2 * n) b
  a : ℝ
  d : ℝ
  size_le : ∀ n : ℕ, logSize (lev n) ≤ a + d * n
  index_le : ∀ n : ℕ, ((Vk n).relIndex Kc : ℝ) ≤ exp (a + d * n)
  cover : ∀ n, ∀ t ∈ good (lev n), X.θ (j t) ∈ Vk n ∧
    ∃ s, Commute s t ∧ ∃ i, (T i).shal (X.θ (j s))

/-- **Proposition 19, abstract form.** If `Bas` is a basis of levels inside the images of
open subgroups, and for every level and every choice of depths there is a family of
levels of linear growth, then no family of sites all moving characters exists. -/
theorem no_sites {Γ V L κ : Type} [Group Γ] [MulAction Γ V] [Finite κ] [Fact l.Prime]
    {Kc : Subgroup X.A} {j : Γ →* X.E} (D : Dense X Kc j) (T : κ → Site X Kc)
    {Md : Crit.Model Γ V} {logSize : L → ℝ} {good : L → Set Γ}
    (hcrit : NoCover Md logSize good)
    (basis : ∀ O : Subgroup X.E, IsOpen (O : Set X.E) → ∃ B, Level X Kc B ∧ B ≤ O.map X.θ ∧
      ∀ i, ∃ m, 1 ≤ m ∧ ∀ g ∈ (T i).L.C m, (T i).ι g ∈ B)
    (levels : ∀ B (m : κ → ℕ), Level X Kc B →
      (∀ i, 1 ≤ m i ∧ ∀ g ∈ (T i).L.C (m i), (T i).ι g ∈ B) →
      Nonempty (Levels X Kc j T B m logSize good))
    (hmove : ∀ i, ∃ w : W X l, w ∉ inv (repA X l) (T i).ι) : False := by
  choose w hw using hmove
  obtain ⟨U, ⟨O, hO, rfl⟩, hfix, hext⟩ := exists_open_ext w
  obtain ⟨B, hB, hBU, hm⟩ := basis O hO
  choose m hm hBm using hm
  obtain ⟨Z⟩ := levels B m hB fun i => ⟨hm i, hBm i⟩
  let S := fun i => (T i).seed hB (hm i) (hBm i) (hw i) fun b hb => hfix i b (hBU hb)
  obtain ⟨ε, hε, hno⟩ := hcrit.no_caught (Fact.out : l.Prime)
  set d := max Z.d 0
  have hd : 0 ≤ d := le_max_right _ _
  set δ := ε / (2 * (d + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨X₀, ⟨n, hn, hsc⟩, hno, hX0⟩ := ((exists_common_scale
    (fun i n X₀ => ∀ s, Seed.Generates (T i).L (T i).ι Kc (T i).c (T i).M s →
      X₀ ≤ dispRank (repA X l) ((S i).win Kc n) s) hδ
    fun i => (S i).exists_scale (T i).amb (T i).isSmooth _ _ hδ).and
      (hno.and (eventually_ge_atTop (max 1 (2 * Z.a / ε))))).exists
  have hX1 : 1 ≤ X₀ := le_trans (le_max_left _ _) hX0
  have hlin : Z.a + Z.d * n ≤ ε * X₀ := by
    have h1 : 2 * Z.a ≤ X₀ * ε := (div_le_iff₀ hε).1 (le_trans (le_max_right _ _) hX0)
    have h2 : Z.d * n ≤ d * (δ * X₀) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)).trans
        (mul_le_mul_of_nonneg_left hn hd)
    have h3 : d * (δ * X₀) ≤ ε * X₀ / 2 := by
      calc d * (δ * X₀) ≤ (d + 1) * (δ * X₀) := by gcongr; linarith
        _ = _ := by simp only [δ]; field_simp
    linarith
  obtain ⟨hF, hidx⟩ := (Z.level n).index_le D
  refine hno (Z.lev n) _ ((Z.size_le n).trans hlin) ((Z.level n).normal D) hF
    (le_trans (by exact_mod_cast hidx) ((Z.index_le n).trans (exp_le_exp.2 hlin)))
    fun t ht => ?_
  obtain ⟨htV, s, hcomm, i, hs⟩ := Z.cover n t ht
  refine ⟨htV, s, ?_, hcomm⟩
  have := (S i).finite_win (T i).amb n
  refine wide_of_dispRank (Z.level n) D ((S i).win_stable n)
    ((S i).win_le_extSub (hext B hBU i) fun k hk g hg b hb =>
      (T i).conj_mem hB (hm i) (hBm i) hk hg (Z.deep n i b hb)) ?_
  rw [kk, one_mul]
  exact Nat.ceil_le.2 (hsc i _ ((T i).gen _ hs))

/-- **Proposition 19.** Suppose that whenever some continuous character of the kernel is
nonzero, there is a family of sites as above. Then the kernel is topologically perfect. -/
theorem perfect_of_sites {Γ V L : Type} [Group Γ] [MulAction Γ V]
    {Kc : Subgroup X.A} {j : Γ →* X.E} (D : Dense X Kc j)
    (h : ∀ (l : ℕ) [Fact l.Prime], layer X l ≠ X.C →
      ∃ (κ : Type) (_ : Finite κ) (T : κ → Site X Kc) (Md : Crit.Model Γ V)
        (logSize : L → ℝ) (good : L → Set Γ), NoCover Md logSize good ∧
        (∀ O : Subgroup X.E, IsOpen (O : Set X.E) → ∃ B, Level X Kc B ∧ B ≤ O.map X.θ ∧
          ∀ i, ∃ m, 1 ≤ m ∧ ∀ g ∈ (T i).L.C m, (T i).ι g ∈ B) ∧
        (∀ B (m : κ → ℕ), Level X Kc B →
          (∀ i, 1 ≤ m i ∧ ∀ g ∈ (T i).L.C (m i), (T i).ι g ∈ B) →
          Nonempty (Levels X Kc j T B m logSize good)) ∧
        ∀ i, ∃ w : W X l, w ∉ inv (repA X l) (T i).ι) :
    (commutator X.C).topologicalClosure = ⊤ := by
  by_contra hne
  obtain ⟨l, hl, y, c, hc⟩ := exists_char hne
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨κ, _, T, Md, logSize, good, h1, h2, h3, h4⟩ :=
    h l fun e => hc (mem_layer.1 (show (c : X.E) ∈ layer X l by rw [e]; exact c.2) y)
  exact no_sites D T h1 h2 h3 h4

end AbelianLayer
