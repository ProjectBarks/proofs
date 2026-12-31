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

public import Fried.Anosov.Band
public import Fried.Anosov.Cells

/-! The rows or the columns of a realization as a family of lanes, and maps of the surface
induced by equivariant maps of the developed lanes. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Fried.Anosov

open Set Filter Topology Function

noncomputable section

/-- One of the two families of cylinders of a gluing. Lane coordinates are `(s, t)`, with `s`
along the lane. -/
structure Lane {A B Q : Type} (G : Gluing A B Q) (I : Type) where
  lab : Q → I
  surj : Surjective lab
  next : Equiv.Perm Q
  across : Equiv.Perm Q
  cyc : ∀ q q', next.SameCycle q q' ↔ lab q = lab q'
  /-- From lane coordinates to cell coordinates; an involution. -/
  sw : Plane → Plane
  sw_sw : ∀ p, sw (sw p) = p
  cont_sw : Continuous sw
  sw_mem : ∀ p, sw p ∈ unitSq ↔ p ∈ unitSq
  glue_next : ∀ {S : Surface} (R : Realization G S) q, ∀ t ∈ Icc (0 : ℝ) 1,
    R.cell q (sw (1, t)) = R.cell (next q) (sw (0, t))
  glue_across : ∀ {S : Surface} (R : Realization G S) q, ∀ s ∈ Icc (0 : ℝ) 1,
    R.cell q (sw (s, 1)) = R.cell (across q) (sw (s, 0))
  compat : ∀ {Y : Type} (g : Q → Plane → Y),
    (∀ q, ∀ t ∈ Icc (0 : ℝ) 1, g q (sw (1, t)) = g (next q) (sw (0, t))) →
    (∀ q, ∀ s ∈ Icc (0 : ℝ) 1, g q (sw (s, 1)) = g (across q) (sw (s, 0))) → Compat G g
  /-- From flat coordinates to adapted coordinates. -/
  ad : Plane ≃ₗ[ℝ] Plane
  /-- The side crossing lane `i`, in flat coordinates. -/
  edge : Gluing.Shape A B → I → Plane
  /-- The side of cell `q` along its lane, in flat coordinates. -/
  side : Gluing.Shape A B → Q → Plane
  side_across : ∀ σ q, side σ (across q) = side σ q
  coord : ∀ σ q p, G.coord σ q (sw p) = p.1 • side σ q + p.2 • edge σ (lab q)
  vec : I → A ⊕ B
  label : ∀ i q, G.label (vec i) q ↔ lab q = i
  shear : ∀ {S : Surface} (R : Realization G S) i f, R.IsShear (vec i) f →
    (∀ q, lab q = i → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      f (R.cell (next^[⌊s⌋₊] q) (sw (Int.fract s, t))) =
        R.cell (next^[⌊s + G.len (vec i) * t⌋₊] q) (sw (Int.fract (s + G.len (vec i) * t), t))) ∧
    ∀ q, lab q ≠ i → ∀ p ∈ unitSq, f (R.cell q p) = R.cell q p

variable {A B Q I : Type} {G : Gluing A B Q} {S : Surface}

/-- The rows. -/
def rows (G : Gluing A B Q) : Lane G A where
  lab := G.row
  surj := G.row_surj
  next := G.right
  across := G.up
  cyc := G.sameCycle_right
  sw p := p
  sw_sw _ := rfl
  cont_sw := continuous_id
  sw_mem _ := Iff.rfl
  glue_next R q _ ht := cell_right R q ht
  glue_across R q _ hs := cell_up R q hs
  compat _ h1 h2 := ⟨h1, h2⟩
  ad := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.neg ℝ)
  edge σ := σ.ey
  side σ q := σ.ex (G.col q)
  side_across σ q := by rw [((G.sameCycle_up q (G.up q)).1 ⟨1, by simp⟩)]
  coord _ _ _ := rfl
  vec := .inl
  label _ _ := Iff.rfl
  shear _ _ _ h := h

/-- The columns. -/
def cols (G : Gluing A B Q) : Lane G B where
  lab := G.col
  surj := G.col_surj
  next := G.up
  across := G.right
  cyc := G.sameCycle_up
  sw := Prod.swap
  sw_sw _ := rfl
  cont_sw := continuous_swap
  sw_mem _ := and_comm
  glue_next R q _ ht := cell_up R q ht
  glue_across R q _ hs := cell_right R q hs
  compat _ h1 h2 := ⟨h2, h1⟩
  ad := LinearEquiv.refl ℝ Plane
  edge σ := σ.ex
  side σ q := σ.ey (G.row q)
  side_across σ q := by rw [((G.sameCycle_right q (G.right q)).1 ⟨1, by simp⟩)]
  coord _ _ _ := add_comm _ _
  vec := .inr
  label _ _ := Iff.rfl
  shear _ _ _ h := h

namespace Lane
variable (Λ : Lane G I)

/-! ### Indexing -/

/-- A base cell of lane `i`. -/
def base (i : I) : Q := (Λ.surj i).choose

lemma lab_base (i : I) : Λ.lab (Λ.base i) = i := (Λ.surj i).choose_spec

/-- The length of lane `i`. -/
def n (i : I) : ℕ := minimalPeriod Λ.next (Λ.base i)

lemma per_mem (q : Q) : q ∈ periodicPts Λ.next := by
  have := G.finite; exact Λ.next.injective.mem_periodicPts q

lemma n_pos (i : I) : 0 < Λ.n i := minimalPeriod_pos_of_mem_periodicPts (Λ.per_mem _)

/-- The `j`-th cell of lane `i`. -/
def idx (i : I) (j : ℤ) : Q := Λ.next^[(j % Λ.n i).toNat] (Λ.base i)

lemma idx_nat (i : I) (j : ℕ) : Λ.idx i j = Λ.next^[j] (Λ.base i) := by
  rw [idx, ← Int.natCast_emod, Int.toNat_natCast, n, iterate_mod_minimalPeriod_eq]

lemma idx_add (i : I) (j m : ℤ) : Λ.idx i (j + m * Λ.n i) = Λ.idx i j := by
  rw [idx, idx, Int.add_mul_emod_self_right]

lemma idx_succ (i : I) (j : ℤ) : Λ.idx i (j + 1) = Λ.next (Λ.idx i j) := by
  obtain ⟨m, a, ha, rfl⟩ := exists_seg (Λ.n_pos i) j
  rw [add_right_comm, idx_add, idx_add, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by simp, idx_nat, idx_nat,
    iterate_succ_apply']

lemma idx_add_nat (i : I) (j : ℤ) (a : ℕ) : Λ.idx i (j + a) = Λ.next^[a] (Λ.idx i j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.cast_succ, ← add_assoc, idx_succ, ih, iterate_succ_apply']

lemma lab_idx (i : I) (j : ℤ) : Λ.lab (Λ.idx i j) = i :=
  ((Λ.cyc _ _).1 ⟨((j % Λ.n i).toNat : ℕ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl⟩).symm.trans
    (Λ.lab_base i)

lemma exists_off (q : Q) : ∃ a < Λ.n (Λ.lab q), Λ.idx (Λ.lab q) a = q := by
  have := G.finite
  obtain ⟨a, ha⟩ := ((Λ.cyc (Λ.base (Λ.lab q)) q).2 (Λ.lab_base _)).exists_nat_pow_eq
  refine ⟨a % Λ.n (Λ.lab q), Nat.mod_lt _ (Λ.n_pos _), ?_⟩
  rw [idx_nat, n, iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, ha]

/-- The position of `q` in its lane. -/
def off (q : Q) : ℕ := (Λ.exists_off q).choose

lemma off_lt (q : Q) : Λ.off q < Λ.n (Λ.lab q) := (Λ.exists_off q).choose_spec.1
lemma idx_off (q : Q) : Λ.idx (Λ.lab q) (Λ.off q) = q := (Λ.exists_off q).choose_spec.2

lemma idx_inj (i : I) {a b : ℕ} (ha : a < Λ.n i) (hb : b < Λ.n i) (h : Λ.idx i a = Λ.idx i b) : a = b := by
  rw [idx_nat, idx_nat] at h; exact iterate_injOn_Iio_minimalPeriod ha hb h

lemma idx_eq_iff (i : I) {j j' : ℤ} : Λ.idx i j = Λ.idx i j' ↔ ∃ m : ℤ, j' = j + m * Λ.n i := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ => by rw [h, idx_add]⟩
  obtain ⟨m, a, ha, rfl⟩ := exists_seg (Λ.n_pos i) j
  obtain ⟨m', b, hb, rfl⟩ := exists_seg (Λ.n_pos i) j'
  rw [idx_add, idx_add] at h
  obtain rfl := Λ.idx_inj i ha hb h
  exact ⟨m' - m, by ring⟩

/-- An enumeration of the cells of a lane. -/
def enum (i : I) : Fin (Λ.n i) ≃ {q // Λ.lab q = i} :=
  Equiv.ofBijective (fun a => ⟨Λ.idx i (a : ℕ), Λ.lab_idx i _⟩)
    ⟨fun a b h => Fin.ext (Λ.idx_inj i a.2 b.2 (congrArg Subtype.val h)), by
      rintro ⟨q, rfl⟩; exact ⟨⟨_, Λ.off_lt q⟩, Subtype.ext (Λ.idx_off q)⟩⟩

lemma len_eq (i : I) : G.len (Λ.vec i) = Λ.n i := by
  rw [Gluing.len, Nat.card_congr ((Equiv.subtypeEquivRight (Λ.label i)).trans (Λ.enum i).symm),
    Nat.card_fin]

/-! ### Development -/

variable (R : Realization G S)

/-- The developed lane. -/
def dev (i : I) (z : Plane) : S := R.cell (Λ.idx i ⌊z.1⌋) (Λ.sw (Int.fract z.1, z.2))

lemma fract_mem (s : ℝ) : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩

lemma dev_eq (i : I) (j : ℤ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Λ.dev R i (j + r, t) = R.cell (Λ.idx i j) (Λ.sw (r, t)) := by
  rcases hr.2.lt_or_eq with h | rfl
  · rw [dev]; simp only [Int.floor_intCast_add, Int.fract_intCast_add, Int.floor_eq_zero_iff.2 ⟨hr.1, h⟩,
      Int.fract_eq_self.2 ⟨hr.1, h⟩, add_zero]
  · rw [Λ.glue_next R _ t ht, ← idx_succ, dev]
    simp only; rw [show (j : ℝ) + 1 = ((j + 1 : ℤ) : ℝ) by simp]; simp

lemma dev_add (i : I) (m : ℤ) (z : Plane) : Λ.dev R i (z.1 + m * Λ.n i, z.2) = Λ.dev R i z := by
  rw [dev, dev, show (m : ℝ) * Λ.n i = ((m * Λ.n i : ℤ) : ℝ) by simp]
  simp only [Int.floor_add_intCast, Int.fract_add_intCast, idx_add]

lemma cont_dev (i : I) : ContinuousOn (Λ.dev R i) strip := by
  refine contOn_of_Icc fun j => ?_
  refine ((R.continuousOn (Λ.idx i j)).comp (s := Icc (j : ℝ) (j + 1) ×ˢ Icc 0 1) (f := fun z : Plane => Λ.sw (z.1 - j, z.2))
    (Λ.cont_sw.comp (by fun_prop)).continuousOn fun z hz => (Λ.sw_mem _).2
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩).congr fun z hz => ?_
  have := Λ.dev_eq R i j (r := z.1 - j) ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ hz.2
  rwa [add_sub_cancel] at this

/-- Lane coordinates of a point of cell `q`. -/
def pos' (q : Q) (p : Plane) : Plane := ((Λ.off q : ℕ) + (Λ.sw p).1, (Λ.sw p).2)

lemma cont_pos' (q : Q) : Continuous (Λ.pos' q) := by
  have := Λ.cont_sw; unfold pos'; fun_prop

lemma sw_mem' {p : Plane} (hp : p ∈ unitSq) : Λ.sw p ∈ unitSq := (Λ.sw_mem _).1 (by rwa [sw_sw])

lemma pos'_mem (q : Q) {p : Plane} (hp : p ∈ unitSq) : Λ.pos' q p ∈ strip := (Λ.sw_mem' hp).2

lemma dev_pos' (q : Q) {p : Plane} (hp : p ∈ unitSq) : Λ.dev R (Λ.lab q) (Λ.pos' q p) = R.cell q p := by
  have h : Λ.sw p ∈ unitSq := (Λ.sw_mem _).1 (by rwa [sw_sw])
  have := Λ.dev_eq R (Λ.lab q) (Λ.off q) h.1 h.2
  rwa [idx_off, sw_sw, Int.cast_natCast] at this


/-! ### Maps of lanes -/

/-- An equivariant family of maps of the developed lanes fixing their sides. -/
structure Good (H : I → Plane → Plane) : Prop where
  cont : ∀ i, Continuous (H i)
  mem : ∀ i, ∀ z ∈ strip, H i z ∈ strip
  per : ∀ i (m : ℤ), ∀ z ∈ strip, H i (z.1 + m * Λ.n i, z.2) = ((H i z).1 + m * Λ.n i, (H i z).2)
  bot : ∀ i s, ∃ m : ℤ, H i (s, 0) = (s + m * Λ.n i, 0)
  top : ∀ i s, ∃ m : ℤ, H i (s, 1) = (s + m * Λ.n i, 1)

/-- The induced map on cells. -/
def onCell (H : I → Plane → Plane) (q : Q) (p : Plane) : S := Λ.dev R (Λ.lab q) (H (Λ.lab q) (Λ.pos' q p))

/-- The induced map of the surface. -/
def map (H : I → Plane → Plane) : S → S := desc R (Λ.onCell R H)

variable {Λ R} {H : I → Plane → Plane}

lemma Good.dev_per (hH : Λ.Good H) (i : I) (m : ℤ) {z : Plane} (hz : z ∈ strip) :
    Λ.dev R i (H i (z.1 + m * Λ.n i, z.2)) = Λ.dev R i (H i z) := by rw [hH.per i m z hz, dev_add]

lemma onCell_idx (hH : Λ.Good H) (i : I) (j : ℤ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Λ.onCell R H (Λ.idx i j) (Λ.sw (r, t)) = Λ.dev R i (H i (j + r, t)) := by
  have h0 := Λ.idx_off (Λ.idx i j)
  rw [Λ.lab_idx] at h0
  obtain ⟨m, hm⟩ := (Λ.idx_eq_iff i).1 h0
  rw [onCell, pos', sw_sw, Λ.lab_idx]
  conv_rhs => rw [hm]
  rw [show (((Λ.off (Λ.idx i j) : ℤ) + m * Λ.n i : ℤ) : ℝ) + r =
    ((Λ.off (Λ.idx i j) : ℕ) : ℝ) + r + m * Λ.n i by push_cast; ring]
  exact (hH.dev_per i m (z := (_, t)) ht).symm

lemma Good.compat (hH : Λ.Good H) : Compat G (Λ.onCell R H) := by
  refine Λ.compat _ (fun q t ht => ?_) fun q s hs => ?_
  · have h1 := onCell_idx (R := R) hH (Λ.lab q) (Λ.off q) one_mem' ht
    have h2 := onCell_idx (R := R) hH (Λ.lab q) (Λ.off q + 1) zero_mem' ht
    rw [idx_off] at h1; rw [idx_succ, idx_off] at h2
    rw [h1, h2]; simp
  · obtain ⟨m, hm⟩ := hH.top (Λ.lab q) (Λ.off q + s)
    obtain ⟨m', hm'⟩ := hH.bot (Λ.lab (Λ.across q)) (Λ.off (Λ.across q) + s)
    have e1 : Λ.onCell R H q (Λ.sw (s, 1)) = R.cell q (Λ.sw (s, 1)) := by
      rw [← Λ.dev_pos' R q ((Λ.sw_mem (s, 1)).2 ⟨hs, one_mem'⟩), onCell, pos', sw_sw, hm]
      exact Λ.dev_add R _ m (_, 1)
    have e2 : Λ.onCell R H (Λ.across q) (Λ.sw (s, 0)) = R.cell (Λ.across q) (Λ.sw (s, 0)) := by
      rw [← Λ.dev_pos' R _ ((Λ.sw_mem (s, 0)).2 ⟨hs, zero_mem'⟩), onCell, pos', sw_sw, hm']
      exact Λ.dev_add R _ m' (_, 0)
    rw [e1, e2, Λ.glue_across R q s hs]

lemma Good.contOn (hH : Λ.Good H) (q : Q) : ContinuousOn (Λ.onCell R H q) unitSq :=
  (Λ.cont_dev R _).comp ((hH.cont _).comp (Λ.cont_pos' q)).continuousOn
    fun _ hp => hH.mem _ _ (Λ.pos'_mem q hp)

lemma Good.continuous (hH : Λ.Good H) : Continuous (Λ.map R H) := cont_desc R hH.compat hH.contOn

lemma Good.map_cell (hH : Λ.Good H) (q : Q) {p : Plane} (hp : p ∈ unitSq) :
    Λ.map R H (R.cell q p) = Λ.onCell R H q p := desc_cell R hH.compat q hp

lemma Good.map_dev (hH : Λ.Good H) (i : I) {z : Plane} (hz : z ∈ strip) :
    Λ.map R H (Λ.dev R i z) = Λ.dev R i (H i z) := by
  rw [dev, hH.map_cell _ ((Λ.sw_mem (Int.fract z.1, z.2)).2 ⟨fract_mem _, hz⟩), onCell_idx hH _ _ (fract_mem _) hz,
    Int.floor_add_fract]

/-- The homeomorphism induced by mutually inverse maps of lanes. -/
def homeo {H' : I → Plane → Plane} (hH : Λ.Good H) (hH' : Λ.Good H')
    (h1 : ∀ i, ∀ z ∈ strip, H' i (H i z) = z) (h2 : ∀ i, ∀ z ∈ strip, H i (H' i z) = z) : S ≃ₜ S where
  toFun := Λ.map R H
  invFun := Λ.map R H'
  left_inv x := by
    obtain ⟨q, p, hp, rfl⟩ := R.surj x
    rw [hH.map_cell q hp, onCell, hH'.map_dev _ (hH.mem _ _ (Λ.pos'_mem q hp)), h1 _ _ (Λ.pos'_mem q hp),
      Λ.dev_pos' R q hp]
  right_inv x := by
    obtain ⟨q, p, hp, rfl⟩ := R.surj x
    rw [hH'.map_cell q hp, onCell, hH.map_dev _ (hH'.mem _ _ (Λ.pos'_mem q hp)), h2 _ _ (Λ.pos'_mem q hp),
      Λ.dev_pos' R q hp]
  continuous_toFun := hH.continuous
  continuous_invFun := hH'.continuous

/-! ### Shears -/

variable (Λ) in
/-- The shear of lane `i` by `k i` turns. -/
def shr (k : I → ℕ) (i : I) (z : Plane) : Plane := (z.1 + k i * Λ.n i * z.2, z.2)

lemma good_shr (k : I → ℕ) : Λ.Good (Λ.shr k) where
  cont i := by unfold shr; fun_prop
  mem _ _ hz := hz
  per i m z _ := by simp only [shr, Prod.mk.injEq, and_true]; ring
  bot i s := ⟨0, by simp [shr]⟩
  top i s := ⟨k i, by simp [shr]⟩

/-- `f` shears each lane by `k i` turns. -/
def Shears (Λ : Lane G I) (R : Realization G S) (k : I → ℕ) (f : S → S) : Prop :=
  ∀ i, ∀ z ∈ strip, f (Λ.dev R i z) = Λ.dev R i (Λ.shr k i z)

lemma Shears.comp {k k' : I → ℕ} {f g : S → S} (hf : Λ.Shears R k f) (hg : Λ.Shears R k' g) :
    Λ.Shears R (fun i => k i + k' i) (g ∘ f) := fun i z hz => by
  rw [comp_apply, hf i z hz, hg i (Λ.shr k i z) hz]; congr 1; simp only [shr, Prod.mk.injEq, and_true]; push_cast; ring

lemma shears_id : Λ.Shears R (fun _ => 0) id := fun i z _ => by simp [shr]

lemma Shears.eq_map {k : I → ℕ} {f : S → S} (hf : Λ.Shears R k f) (x : S) : f x = Λ.map R (Λ.shr k) x := by
  obtain ⟨q, p, hp, rfl⟩ := R.surj x
  rw [(good_shr k).map_cell q hp, onCell, ← hf _ _ (Λ.pos'_mem q hp), Λ.dev_pos' R q hp]

lemma dev_nat (i : I) (a : ℕ) {s t : ℝ} (hs : 0 ≤ s) :
    Λ.dev R i ((a : ℝ) + s, t) = R.cell (Λ.next^[⌊s⌋₊] (Λ.idx i a)) (Λ.sw (Int.fract s, t)) := by
  rw [dev, ← idx_add_nat, Int.natCast_floor_eq_floor hs]
  simp only [Int.floor_natCast_add, Int.fract_natCast_add]

open Classical in
lemma shears_of_isShear {i : I} {f : S ≃ₜ S} (hf : R.IsShear (Λ.vec i) f) :
    Λ.Shears R (fun i' => if i' = i then 1 else 0) f := by
  intro i' z hz
  obtain ⟨h1, h2⟩ := Λ.shear R i f hf
  obtain ⟨m, a, ha, hm⟩ := exists_seg (Λ.n_pos i') ⌊z.1⌋
  set r := Int.fract z.1
  have hr := fract_mem z.1
  have ez : z = ((a : ℝ) + r + m * Λ.n i', z.2) := by
    refine Prod.ext ?_ rfl
    have : (⌊z.1⌋ : ℝ) = a + m * Λ.n i' := by exact_mod_cast hm
    simp only [r, Int.fract]; linarith
  rw [ez, (good_shr (Λ := Λ) _).per i' m (z := ((a : ℝ) + r, z.2)) hz, Λ.dev_add R i' m,
    Λ.dev_add R i' m (z := ((a : ℝ) + r, z.2)), dev_nat i' a hr.1]
  by_cases e : i' = i
  · subst e
    have := h1 _ (Λ.lab_idx i' a) r hr z.2 hz
    rw [Λ.len_eq] at this
    rw [this, show Λ.shr (fun i => if i = i' then 1 else 0) i' ((a : ℝ) + r, z.2) =
      ((a : ℝ) + (r + Λ.n i' * z.2), z.2) by simp [shr]; ring, dev_nat i' a (add_nonneg hr.1
        (mul_nonneg (Nat.cast_nonneg _) hz.1))]
  · simp only [shr, e, ite_false, Nat.cast_zero, zero_mul, add_zero]
    rw [dev_nat i' a hr.1]
    exact h2 _ (fun h => e (by rw [← Λ.lab_idx i' (a + ⌊r⌋₊), idx_add_nat, h])) _
      ((Λ.sw_mem _).2 ⟨fract_mem _, hz⟩)

end Lane

end

end Fried.Anosov
