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

public import Fried.Full.GeoContracts
public import Fried.Anosov.Recut
public import Fried.Full.Twists.Frame

/-! Re-cutting the rows or the columns of a gluing between two valid shapes that differ by
twists of arbitrary sign, with adapted coordinates chosen separately in each lane. -/

@[expose] public section


set_option linter.unusedSectionVars false

namespace Fried.Full.Twists

open Set Filter Topology Fried.Anosov Fried.Anosov.Lane

noncomputable section

variable {A B Q I : Type} {G : Gluing A B Q} {S : Surface}

/-- Adapted coordinates for lane `i`. -/
structure Frame (Λ : Lane G I) (σ σ' : Gluing.Shape A B) (k : I → ℤ) (i : I) where
  ad : Plane ≃ₗ[ℝ] Plane
  side : ∀ a < Λ.n i, 0 < (ad (Λ.side σ (Λ.idx i a))).1 ∧ 0 < (ad (Λ.side σ (Λ.idx i a))).2
  cross : Cross (ad (Λ.edge σ i))
  cross' : Cross (ad (Λ.edge σ' i))
  edge : Λ.edge σ' i = Λ.edge σ i - (k i : ℝ) • Λ.total σ i

/-- `σ'` arises from `σ` by twists of arbitrary sign along the lanes of `Λ`, and both shapes
have orientation `s`. -/
structure Twist (Λ : Lane G I) (σ σ' : Gluing.Shape A B) (k : I → ℤ) (s : ℝ) : Prop where
  side : ∀ q, Λ.side σ' q = Λ.side σ q
  edge : ∀ i, Λ.edge σ' i = Λ.edge σ i - (k i : ℝ) • Λ.total σ i
  pos : ∀ q, 0 < s * wedge (Λ.edge σ (Λ.lab q)) (Λ.side σ q)
  pos' : ∀ q, 0 < s * wedge (Λ.edge σ' (Λ.lab q)) (Λ.side σ q)

variable {Λ : Lane G I} {σ σ' : Gluing.Shape A B} {k : I → ℤ}

lemma Twist.nonempty_frame {s : ℝ} (T : Twist Λ σ σ' k s) (i : I) :
    Nonempty (Frame Λ σ σ' k i) := by
  obtain ⟨ad, h1, h2, h3⟩ := exists_frame (Λ.n_pos i) (fun a => Λ.side σ (Λ.idx i a))
    (Λ.edge σ i) (Λ.total σ i) (k i) s rfl
    (fun a _ => by simpa only [lab_idx] using T.pos (Λ.idx i a))
    (fun a _ => by simpa only [lab_idx, T.edge] using T.pos' (Λ.idx i a))
  exact ⟨⟨ad, h1, h2, by rwa [T.edge], T.edge i⟩⟩

namespace Frame
variable {i : I} (F : Frame Λ σ σ' k i)

/-- The chain of the lane. -/
def C : Chain := ⟨Λ.n i, Λ.n_pos i, fun a => F.ad (Λ.side σ (Λ.idx i a)), F.side⟩

lemma C_V : F.C.V = F.ad (Λ.total σ i) := by
  rw [total, map_sum]
  ext <;> simp [Chain.V, plPer, C, Prod.fst_sum, Prod.snd_sum]

lemma C_L (j : ℤ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    F.C.L (j + r) = F.C.L j + r • F.ad (Λ.side σ (Λ.idx i j)) := by
  obtain ⟨a, -, hj, h⟩ := F.C.L_seg j
  rw [h r hr]
  change _ + r • F.ad (Λ.side σ (Λ.idx i a)) = _
  congr 3
  change j % Λ.n i = a at hj
  rw [idx, idx, ← hj, Int.emod_emod]

lemma Φ_eq {τ : Gluing.Shape A B} (hτ : ∀ q, Λ.side τ q = Λ.side σ q) (j : ℤ) {r t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    F.C.Φ (F.ad (Λ.edge τ i)) (j + r, t) =
      F.C.L j + F.ad (G.coord τ (Λ.idx i j) (Λ.sw (r, t))) := by
  rw [Chain.Φ, Λ.coord, Λ.lab_idx, hτ, map_add, map_smul, map_smul]
  simp only [F.C_L j hr, add_assoc]

lemma edge_eq : F.ad (Λ.edge σ' i) = F.ad (Λ.edge σ i) - (k i : ℝ) • F.C.V := by
  rw [F.edge, C_V, map_sub, map_smul]

lemma edge_eq' : F.ad (Λ.edge σ i) = F.ad (Λ.edge σ' i) - ((-k i : ℤ) : ℝ) • F.C.V := by
  rw [edge_eq]; simp

/-- The re-cutting in lane coordinates. -/
def fwd : Plane → Plane := F.C.cut (F.ad (Λ.edge σ i)) F.cross'

/-- Its inverse. -/
def bwd : Plane → Plane := F.C.cut (F.ad (Λ.edge σ' i)) F.cross

end Frame

section Family
variable (F : ∀ i, Frame Λ σ σ' k i) (R : Realization G S)

lemma good_fwd : Λ.Good fun i => (F i).fwd where
  cont i := Chain.cont_cut _ _ _
  mem i _ hz := Chain.cut_mem _ (F i).cross (F i).cross' (F i).edge_eq hz
  per i m z _ := Chain.cut_add _ _ _ m z
  bot i s := ⟨0, by simp [Frame.fwd, Chain.cut_bot]⟩
  top i s := ⟨k i, Chain.cut_top _ _ (F i).edge_eq s⟩

lemma good_bwd : Λ.Good fun i => (F i).bwd where
  cont i := Chain.cont_cut _ _ _
  mem i _ hz := Chain.cut_mem _ (F i).cross' (F i).cross (F i).edge_eq' hz
  per i m z _ := Chain.cut_add _ _ _ m z
  bot i s := ⟨0, by simp [Frame.bwd, Chain.cut_bot]⟩
  top i s := ⟨-k i, Chain.cut_top _ _ (F i).edge_eq' s⟩

/-- The re-cutting homeomorphism. -/
def homeo : S ≃ₜ S :=
  Lane.homeo (R := R) (good_fwd F) (good_bwd F)
    (fun _ z _ => Chain.cut_cut _ _ _ z) fun _ z _ => Chain.cut_cut _ _ _ z

lemma finAff_homeo (hs : ∀ q, Λ.side σ' q = Λ.side σ q) : FinAff R σ σ' (homeo F R) := by
  intro q p hp
  set i := Λ.lab q
  set C := (F i).C
  set ad := (F i).ad
  set w := fun p' => (F i).fwd (Λ.pos' q p')
  have hw : Continuous w := ((good_fwd F).cont i).comp (Λ.cont_pos' q)
  refine ⟨(fun j : ℤ => ad.symm (C.L (Λ.off q) - C.L j)) '' Icc (⌊(w p).1⌋ - 1) (⌊(w p).1⌋ + 1),
    (finite_Icc _ _).image _, ?_⟩
  have : ∀ᶠ p' in 𝓝 p, (w p').1 ∈ Ioo ((⌊(w p).1⌋ : ℝ) - 1) (⌊(w p).1⌋ + 2) :=
    hw.fst.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith [Int.floor_le (w p).1])
      (by linarith [Int.lt_floor_add_one (w p).1]))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with p' hp' hb
  have hwm : w p' ∈ strip := (good_fwd F).mem i _ (Λ.pos'_mem q hp')
  refine ⟨Λ.idx i ⌊(w p').1⌋, Λ.sw (Int.fract (w p').1, (w p').2),
    (Λ.sw_mem _).2 ⟨fract_mem _, hwm⟩,
    (good_fwd F).map_cell q hp', ⌊(w p').1⌋, ⟨?_, ?_⟩, ?_⟩
  · exact Int.le_floor.2 (by push_cast; exact hb.1.le)
  · have := Int.floor_lt.2 (show (w p').1 < ((⌊(w p).1⌋ + 2 : ℤ) : ℝ) by push_cast; exact hb.2)
    omega
  · dsimp only; rw [LinearEquiv.symm_apply_eq, map_sub]
    have e1 := (F i).Φ_eq (τ := σ) (fun _ => rfl) (Λ.off q) (t := (Λ.sw p').2) (Λ.sw_mem' hp').1
    rw [idx_off, sw_sw] at e1
    have e2 : C.Φ (ad (Λ.edge σ' i)) (w p') = C.Φ (ad (Λ.edge σ i)) (Λ.pos' q p') :=
      Chain.Φ_Ψ _ _ _
    have e3 := (F i).Φ_eq hs ⌊(w p').1⌋ (t := (w p').2) (fract_mem (w p').1)
    rw [Int.floor_add_fract] at e3
    change C.Φ (ad (Λ.edge σ' i)) (w p') = C.L _ + ad _ at e3
    rw [e3] at e2
    have e4 : C.Φ (ad (Λ.edge σ i)) (Λ.pos' q p') = C.L (Λ.off q) + ad (G.coord σ q p') := by
      simpa [pos'] using e1
    rw [e4] at e2
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← e2, add_sub_cancel_left]

end Family

lemma Twist.exists_finAff {s : ℝ} (T : Twist Λ σ σ' k s) (R : Realization G S) :
    ∃ h : S ≃ₜ S, FinAff R σ σ' h :=
  have F := fun i => (T.nonempty_frame i).some
  ⟨homeo F R, finAff_homeo F R T.side⟩

/-! ### Totals along rows and columns -/

lemma total_eq {J : Type} [Fintype J] (Λ : Lane G I) (f : Q → J) (v : J → Plane)
    (hv : ∀ q, Λ.side σ q = v (f q)) (c : J → ℕ) (i : I)
    (hc : ∀ j, c j = Nat.card {q // Λ.lab q = i ∧ f q = j}) :
    Λ.total σ i = ∑ j, (c j : ℝ) • v j := by
  classical
  have := G.finite
  have := Fintype.ofFinite Q
  rw [total, ← Fin.sum_univ_eq_sum_range (fun a => Λ.side σ (Λ.idx i a)),
    Fintype.sum_equiv (Λ.enum i) (fun a : Fin (Λ.n i) => Λ.side σ (Λ.idx i (a : ℕ))) (fun q => v (f q.1)) fun a => hv _,
    ← Finset.sum_fiberwise Finset.univ (fun q : {q // Λ.lab q = i} => f q.1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2], Finset.sum_const,
    hc, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ fun q => f q = j).symm,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_smul_eq_nsmul]

lemma total_rows [Fintype B] (σ : Gluing.Shape A B) (a : A) :
    (rows G).total σ a = rowTotal G σ a :=
  total_eq (rows G) G.col σ.ex (fun _ => rfl) _ a fun _ => rfl

lemma total_cols [Fintype A] (σ : Gluing.Shape A B) (b : B) :
    (cols G).total σ b = colTotal G σ b :=
  total_eq (cols G) G.row σ.ey (fun _ => rfl) _ b fun _ =>
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)

/-! ### Proposition 6.3 -/

theorem recut : Fried.Full.Contract.Recut := by
  intro A B Q _ _ G S R σ σ' hσ hσ' h
  rcases h with ⟨k, hey, hex⟩ | ⟨k, hex, hey⟩
  · refine Twist.exists_finAff (Λ := cols G) (k := fun b => -k b) (s := 1)
      ⟨fun q => congrFun hey _, fun b => ?_, fun q => ?_, fun q => ?_⟩ R
    · rw [total_cols]; simp [cols, hex]
    · simpa [cols, wedge] using hσ q
    · simpa [cols, wedge, hey] using hσ' q
  · refine Twist.exists_finAff (Λ := rows G) (k := fun a => -k a) (s := -1)
      ⟨fun q => congrFun hex _, fun a => ?_, fun q => ?_, fun q => ?_⟩ R
    · rw [total_rows]; simp [rows, hey]
    · have := hσ q; simp only [rows, wedge]; linarith
    · have := hσ' q; simp only [rows, wedge, ← hex]; linarith

end

end Fried.Full.Twists
