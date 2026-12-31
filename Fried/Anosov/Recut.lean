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

public import Fried.Anosov.Lane

/-! Re-cutting the lanes of a realization: a homeomorphism that is the identity in flat
coordinates between two shapes and is homotopic to a multitwist. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Fried.Anosov

open Set Filter Topology Function

noncomputable section

variable {A B Q I : Type} {G : Gluing A B Q} {S : Surface}

namespace Lane
variable (Λ : Lane G I) (R : Realization G S)

/-- The shape `σ` has the right signs along the lanes. -/
structure Fits (σ : Gluing.Shape A B) : Prop where
  side : ∀ q, 0 < (Λ.ad (Λ.side σ q)).1 ∧ 0 < (Λ.ad (Λ.side σ q)).2
  edge : ∀ i, Cross (Λ.ad (Λ.edge σ i))

/-- The sum of the sides along lane `i`. -/
def total (σ : Gluing.Shape A B) (i : I) : Plane := ∑ a ∈ Finset.range (Λ.n i), Λ.side σ (Λ.idx i a)

/-- The chain of lane `i`. -/
def chain {σ : Gluing.Shape A B} (hσ : Λ.Fits σ) (i : I) : Chain :=
  ⟨Λ.n i, Λ.n_pos i, fun a => Λ.ad (Λ.side σ (Λ.idx i a)), fun _ _ => hσ.side _⟩

variable {Λ} {σ σ' : Gluing.Shape A B} (hσ : Λ.Fits σ)

lemma chain_V (i : I) : (Λ.chain hσ i).V = Λ.ad (Λ.total σ i) := by
  rw [total, map_sum]
  ext <;> simp [Chain.V, plPer, chain, Prod.fst_sum, Prod.snd_sum]

lemma chain_L (i : I) (j : ℤ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (Λ.chain hσ i).L (j + r) = (Λ.chain hσ i).L j + r • Λ.ad (Λ.side σ (Λ.idx i j)) := by
  obtain ⟨a, ha, hj, h⟩ := (Λ.chain hσ i).L_seg j
  rw [h r hr]
  change _ + r • Λ.ad (Λ.side σ (Λ.idx i a)) = _
  congr 3
  change j % Λ.n i = a at hj
  rw [idx, idx, ← hj, Int.emod_emod]

lemma Φ_eq (i : I) (j : ℤ) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (Λ.chain hσ i).Φ (Λ.ad (Λ.edge σ i)) (j + r, t) =
      (Λ.chain hσ i).L j + Λ.ad (G.coord σ (Λ.idx i j) (Λ.sw (r, t))) := by
  rw [Chain.Φ, Λ.coord, Λ.lab_idx, map_add, map_smul, map_smul]
  simp only [chain_L hσ i j hr, add_assoc]

lemma good_cut {e e' : I → Plane} (he : ∀ i, Cross (e i)) (he' : ∀ i, Cross (e' i)) (c : I → ℤ)
    (hc : ∀ i, e' i = e i - (c i : ℝ) • (Λ.chain hσ i).V) :
    Λ.Good fun i => (Λ.chain hσ i).cut (e i) (he' i) where
  cont i := Chain.cont_cut _ _ _
  mem i _ hz := Chain.cut_mem _ (he i) (he' i) (hc i) hz
  per i m z _ := Chain.cut_add _ _ _ m z
  bot i s := ⟨0, by simp [Chain.cut_bot]⟩
  top i s := ⟨c i, Chain.cut_top _ _ (hc i) s⟩

/-- `σ'` arises from `σ` by `k i` twists in lane `i`. -/
structure Twisted (Λ : Lane G I) (σ σ' : Gluing.Shape A B) (k : I → ℕ) : Prop where
  fits : Λ.Fits σ
  fits' : Λ.Fits σ'
  side : ∀ q, Λ.side σ' q = Λ.side σ q
  edge : ∀ i, Λ.edge σ' i = Λ.edge σ i - (k i : ℝ) • Λ.total σ i

namespace Twisted
variable {k : I → ℕ} (T : Λ.Twisted σ σ' k)
include T

lemma edge_eq (i : I) : Λ.ad (Λ.edge σ' i) = Λ.ad (Λ.edge σ i) - ((k i : ℤ) : ℝ) • (Λ.chain T.fits i).V := by
  rw [T.edge, chain_V, map_sub, map_smul]; simp

lemma edge_eq' (i : I) : Λ.ad (Λ.edge σ i) = Λ.ad (Λ.edge σ' i) - ((-(k i : ℤ) : ℤ) : ℝ) • (Λ.chain T.fits i).V := by
  rw [edge_eq T]; simp


/-- The re-cutting in lane coordinates. -/
def fwd (i : I) : Plane → Plane := (Λ.chain T.fits i).cut (Λ.ad (Λ.edge σ i)) (T.fits'.edge i)

/-- Its inverse. -/
def bwd (i : I) : Plane → Plane := (Λ.chain T.fits i).cut (Λ.ad (Λ.edge σ' i)) (T.fits.edge i)

lemma good_fwd : Λ.Good (fwd T) := good_cut T.fits T.fits.edge T.fits'.edge _ (edge_eq T)
lemma good_bwd : Λ.Good (bwd T) := good_cut T.fits T.fits'.edge T.fits.edge _ (edge_eq' T)

/-- The re-cutting homeomorphism. -/
def recut : S ≃ₜ S :=
  homeo (R := R) (good_fwd T) (good_bwd T)
    (fun i z _ => Chain.cut_cut _ _ _ z) fun i z _ => Chain.cut_cut _ _ _ z

lemma finAff_recut : FinAff R σ σ' (T.recut R) := by
  intro q p hp
  set i := Λ.lab q
  set C := Λ.chain T.fits i
  set w := fun p' => fwd T i (Λ.pos' q p')
  have hw : Continuous w := ((good_fwd T).cont i).comp (Λ.cont_pos' q)
  refine ⟨(fun j : ℤ => Λ.ad.symm (C.L (Λ.off q) - C.L j)) '' Icc (⌊(w p).1⌋ - 1) (⌊(w p).1⌋ + 1),
    (finite_Icc _ _).image _, ?_⟩
  have : ∀ᶠ p' in 𝓝 p, (w p').1 ∈ Ioo ((⌊(w p).1⌋ : ℝ) - 1) (⌊(w p).1⌋ + 2) :=
    hw.fst.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith [Int.floor_le (w p).1])
      (by linarith [Int.lt_floor_add_one (w p).1]))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with p' hp' hb
  have hwm : w p' ∈ strip := (good_fwd T).mem i _ (Λ.pos'_mem q hp')
  refine ⟨Λ.idx i ⌊(w p').1⌋, Λ.sw (Int.fract (w p').1, (w p').2),
    (Λ.sw_mem _).2 ⟨fract_mem _, hwm⟩,
    (good_fwd T).map_cell q hp', ⌊(w p').1⌋, ⟨?_, ?_⟩, ?_⟩
  · exact Int.le_floor.2 (by push_cast; exact hb.1.le)
  · have := Int.floor_lt.2 (show (w p').1 < ((⌊(w p).1⌋ + 2 : ℤ) : ℝ) by push_cast; exact hb.2)
    omega
  · dsimp only; rw [LinearEquiv.symm_apply_eq, map_sub]
    have e1 := Φ_eq T.fits i (Λ.off q) (t := (Λ.sw p').2) (Λ.sw_mem' hp').1
    rw [idx_off, sw_sw] at e1
    have e2 : C.Φ (Λ.ad (Λ.edge σ' i)) (w p') = C.Φ (Λ.ad (Λ.edge σ i)) (Λ.pos' q p') := Chain.Φ_Ψ _ _ _
    have e3 : C.Φ (Λ.ad (Λ.edge σ' i)) (w p') = C.L ⌊(w p').1⌋ +
        Λ.ad (G.coord σ' (Λ.idx i ⌊(w p').1⌋) (Λ.sw (Int.fract (w p').1, (w p').2))) := by
      rw [Chain.Φ, Λ.coord, Λ.lab_idx, T.side, map_add, map_smul, map_smul,
        ← add_assoc, ← chain_L T.fits i _ (fract_mem _), Int.floor_add_fract]
    rw [e3] at e2
    have e4 : C.Φ (Λ.ad (Λ.edge σ i)) (Λ.pos' q p') = C.L (Λ.off q) + Λ.ad (G.coord σ q p') := by
      simpa [pos'] using e1
    rw [e4] at e2
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← e2, add_sub_cancel_left]

/-! ### Homotopy to the shear -/

/-- Interpolation between the re-cutting and the shear. -/
def mix (τ : ℝ) (i : I) (z : Plane) : Plane := (1 - τ) • fwd T i z + τ • Λ.shr k i z

lemma mix_zero : mix T 0 = fwd T := by ext <;> simp [mix]
lemma mix_one : mix T 1 = Λ.shr k := by ext <;> simp [mix]

lemma cont_mix (i : I) : Continuous fun z : ℝ × Plane => mix T z.1 i z.2 := by
  have h1 := ((good_fwd T).cont i).comp (continuous_snd (X := ℝ))
  have h2 := ((good_shr (Λ := Λ) k).cont i).comp (continuous_snd (X := ℝ))
  unfold mix; fun_prop

lemma good_mix {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : Λ.Good (mix T τ) where
  cont i := (cont_mix T i).comp (f := fun z => (τ, z)) (by fun_prop)
  mem i z hz := by
    have a := (good_fwd T).mem i z hz
    change (1 - τ) * (fwd T i z).2 + τ * z.2 ∈ Icc (0 : ℝ) 1
    constructor <;> nlinarith [a.1, a.2, hz.1, hz.2, hτ.1, hτ.2]
  per i m z hz := by
    simp only [mix, (good_fwd T).per i m z hz, (good_shr k).per i m z hz]
    ext <;> simp <;> ring
  bot i s := ⟨0, by
    simp [mix, fwd, shr, Chain.cut_bot]; ring⟩
  top i s := ⟨k i, by
    rw [mix, fwd, Chain.cut_top _ _ (edge_eq T i)]
    ext <;> simp [shr, chain] <;> ring⟩

lemma homotopic_recut {g : S ≃ₜ S} (hg : Λ.Shears R k g) : Homotopic (T.recut R) g := by
  refine ⟨⟨⟨fun z => Λ.map R (mix T z.1) z.2, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · refine cont_param R (f := fun z : unitInterval × S => Λ.map R (mix T z.1) z.2) fun q => ?_
    refine ((Λ.cont_dev R (Λ.lab q)).comp (s := univ ×ˢ unitSq)
      (f := fun z : unitInterval × Plane => mix T z.1 (Λ.lab q) (Λ.pos' q z.2))
      ((cont_mix T _).comp (f := fun z : unitInterval × Plane => ((z.1 : ℝ), Λ.pos' q z.2))
        ((continuous_subtype_val.comp continuous_fst).prodMk ((Λ.cont_pos' q).comp continuous_snd))).continuousOn
      fun z hz => (good_mix T z.1.2).mem _ _ (Λ.pos'_mem q hz.2)).congr fun z hz => ?_
    exact (good_mix T z.1.2).map_cell q hz.2
  · simp only [ContinuousMap.coe_mk, Icc.coe_zero, mix_zero T]; rfl
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, mix_one T]; exact (hg.eq_map x).symm

end Twisted

end Lane

end

end Fried.Anosov
