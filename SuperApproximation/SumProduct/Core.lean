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

public import SuperApproximation.SumProduct.Rows
public import SuperApproximation.SumProduct.Lift

@[expose] public section

set_option linter.all false

namespace SumProduct

open Finset
set_option linter.style.openClassical false
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section


open Real (exp log)
open VF (red rep)

/-! # The core argument -/

theorem cnt_shift {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (Q : G → Prop) :
    cnt (fun h => Q (a + h)) = cnt Q := cnt_equiv (Equiv.addLeft a) Q

theorem cnt_or_le {X : Type*} [Fintype X] (Q Q' : X → Prop) :
    cnt (fun x => Q x ∨ Q' x) ≤ cnt Q + cnt Q' := cnt_le_add fun _ => id

namespace VF
variable {L : Type} [Field L] {V : VF L} {k r : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

/-- The zero map. -/
def AVH.nil (V : VF L) (G : Type) [AddCommGroup G] (k : ℕ) (b : ℤ) : V.AVH G k b :=
  ⟨fun _ => 0, fun _ => V.dv_zero _, fun _ _ => by simpa using V.dv_zero _⟩

variable {Y : Fin r → Fin k → L}

/-- Composition with the residual. -/
def AVH.res {b : ℤ} (Φ : V.AVH G k b) (F : V.Frame Y) : V.AVH G k b where
  f x := F.res (Φ.f x)
  mem x := F.dv_res (Φ.mem x)
  add x y := by rw [← F.res_add, ← F.res_sub]; exact F.dv_res (Φ.add x y)

/-- The homomorphism at a good place. -/
theorem exists_loc (F : V.Frame Y) (σ : G → Fin k → L) (hσ : ∀ x, V.DV 0 (σ x)) {b N : ℤ}
    (hb : 1 ≤ b) (hN : F.g + 1 ≤ N) {ξ : Fin k → L} (hξ : V.DV 0 ξ)
    (hY0 : ∀ j, V.DV 0 (Y j)) (hY : ∀ j, V.D N (ξ ⬝ᵥ Y j)) (val : G → L)
    (hval : ∀ x, V.D 1 (ξ ⬝ᵥ σ x - val x)) (hadd : ∀ x y, V.D 1 (val (x + y) - (val x + val y)))
    (h : (32 : ℕ) * cnt (fun t : G × G => σ t.1 + σ t.2 - σ (t.1 + t.2) ∉ F.sub b) ≤
      Fintype.card (G × G)) :
    ∃ Φ : V.AVH G k b, 16 * cnt (fun x => ¬ V.DV b (F.res (σ x) - Φ.f x)) ≤ Fintype.card G ∧
      ∀ x, ¬ V.D 1 (val x) → ∃ l, V.Ex 0 (F.res (Φ.f x) l) := by
  have e : cnt (fun t : G × G => ¬ V.DV b (F.res (σ t.1) + F.res (σ t.2) - F.res (σ (t.1 + t.2)))) =
      cnt (fun t : G × G => σ t.1 + σ t.2 - σ (t.1 + t.2) ∉ F.sub b) :=
    cnt_congr fun t => by
      change _ ↔ ¬ V.DV b (F.res _)
      rw [F.res_sub, F.res_add]
  obtain ⟨Φ₀, hΦ₀⟩ := exists_avh (fun x => F.res (σ x)) (fun x => F.dv_res (hσ x)) (m := 32)
    (by norm_num) (by rw [e]; exact h)
  push_cast at hΦ₀
  let Φ := Φ₀.res F
  have hΦ : 16 * cnt (fun x => ¬ V.DV b (F.res (σ x) - Φ.f x)) ≤ Fintype.card G := by
    have : cnt (fun x => ¬ V.DV b (F.res (σ x) - Φ.f x)) ≤
        cnt (fun x => ¬ V.DV b (F.res (σ x) - Φ₀.f x)) := cnt_mono fun x h h' => h (by
      have := F.dv_res h'
      rwa [F.res_sub, F.res_res] at this)
    linarith
  refine ⟨Φ, hΦ, fun x hx => ?_⟩
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨y, hy1, hy2⟩ := exists_not_two (fun y => ¬ V.DV b (F.res (σ (x + y)) - Φ.f (x + y)))
    (fun y => ¬ V.DV b (F.res (σ y) - Φ.f y)) (by
      rw [cnt_shift x fun y => ¬ V.DV b (F.res (σ y) - Φ.f y)]; linarith)
  rw [not_not] at hy1 hy2
  have key : ∀ y, V.DV b (F.res (σ y) - Φ.f y) → V.D 1 (ξ ⬝ᵥ Φ.f y - val y) := by
    intro y hy
    have h1 : V.D 1 (ξ ⬝ᵥ (F.res (σ y) - Φ.f y)) := V.dot hξ hy (by omega)
    rw [dotProduct_sub] at h1
    exact V.trans (V.trans (V.symm h1) (V.mono (F.d_res_sub hY0 hY (hσ y)) (by omega))) (hval y)
  have h3 : V.D 1 (ξ ⬝ᵥ (Φ.f (x + y) - (Φ.f x + Φ.f y))) := V.dot hξ (Φ.add x y) (by omega)
  rw [dotProduct_sub, dotProduct_add] at h3
  have h4 : V.D 1 (ξ ⬝ᵥ Φ.f x - val x) := by
    convert V.sub (V.sub (key _ hy1) (key _ hy2)) (V.sub h3 (hadd x y)) using 1; ring
  have e2 : F.res (Φ.f x) = Φ.f x := F.res_res _
  rw [e2]
  obtain ⟨l, hl⟩ := V.exists_not_dv (i := 1) (a := Φ.f x) fun h =>
    hx (V.of_sub (V.symm h4) (V.dot hξ h (by simp)))
  exact ⟨l, Φ.mem x l, hl⟩

/-- The property of the form `lam` at a good place. -/
def LamOK (F : V.Frame Y) (lam : Fin k → L) : Prop :=
  ∀ (b : ℤ) z, (∀ C, (∀ j, V.DV 0 (C j)) → V.D b (vol C (Fin.cons z Y))) → V.D b (lam ⬝ᵥ z)

variable {F : V.Frame Y} {lam : Fin k → L}

theorem LamOK.d (hl : LamOK F lam) (c : ℤ) (z : Fin k → L) (hz : V.DV c (F.res z)) :
    V.D (F.g + c) (lam ⬝ᵥ z) := hl _ z fun _ hC => F.d_vol_cons hC hz

theorem LamOK.d' (hl : LamOK F lam) (c : ℤ) (z : Fin k → L) (hz : V.DV c z) :
    V.D (F.g + c) (lam ⬝ᵥ z) := hl.d c z (F.dv_res hz)

theorem LamOK.res (hl : LamOK F lam) (c : ℤ) (z : Fin k → L) :
    V.D (F.g + c) (lam ⬝ᵥ F.res z - lam ⬝ᵥ z) := by
  rw [← dotProduct_sub]
  refine hl.d c _ ?_
  rw [F.res_sub, F.res_res, sub_self]; exact V.dv_zero _

theorem LamOK.lift (hl : LamOK F lam) {b : ℤ} (Φ : V.AVH G k b) (σ : G → Fin k → L) (a y : G)
    (h1 : V.DV b (F.res (σ (a + y)) - Φ.f (a + y))) (h2 : V.DV b (F.res (σ y) - Φ.f y)) :
    V.D (F.g + b) (lam ⬝ᵥ (σ (a + y) - σ y) - lam ⬝ᵥ Φ.f a) := by
  have h3 := hl.d b (σ (a + y) - σ y - (F.res (σ (a + y)) - F.res (σ y))) (by
    rw [F.res_sub, F.res_sub, F.res_sub, F.res_res, F.res_res, sub_self]; exact V.dv_zero _)
  have h4 := hl.d' b (F.res (σ (a + y)) - F.res (σ y) - Φ.f a) fun l => by
    convert V.add (V.sub (h1 l) (h2 l)) (Φ.add a y l) using 1
    simp; ring
  convert V.add h3 h4 using 1
  simp only [dotProduct_sub]; ring

end VF


/-- The precision of the core argument. -/
def coreN (k s Lw : ℕ) : ℕ := 2 * (2 * k + 2) * s + 34 + Lw

/-- The depth of the covering. -/
def coreM (k s Lw : ℕ) : ℕ := (k + 1) * coreN k s Lw + s

/-- The degree of the output. -/
def coreDeg (k : ℕ) : ℕ := (2 * k + 3) + (2 * k + 3)

/-- The size of the output. -/
def coreW (k d : ℕ) : ℕ := Sys.endW d (formW k 2 (32 * 3))

/-- The fraction of weight kept. -/
def coreFrac (k : ℕ) : ℝ := (1 / 8) ^ k * (1 / 2) * (1 / 2) / 2

/-- The bound on the depth of the output. -/
def coreB (k s Lw : ℕ) : ℕ := (2 * k + 1) * coreN k s Lw

/-- The loss in one selection step. -/
def coreEps (k : ℕ) : ℝ := 1 / (2 * (2 * k + 2 : ℕ))

theorem coreEps_mul (k : ℕ) : ((2 * k + 2 : ℕ) : ℝ) * coreEps k = 1 / 2 := by
  unfold coreEps; push_cast; field_simp

theorem coreEps_nonneg (k : ℕ) : 0 ≤ coreEps k := by unfold coreEps; positivity

theorem coreEps_le (k : ℕ) : coreEps k ≤ 1 := by
  unfold coreEps; rw [div_le_one (by positivity)]; push_cast; linarith

theorem core_arith {e u k s Lw : ℕ} (he : 0 < e) (hu : 1 ≤ u) :
    2 * (1 + ((2 * k + 2 : ℕ) : ℤ) * (e * (s * u) : ℕ)) + 2 * (e * (16 * u) : ℕ) +
      (e * (Lw * u) : ℕ) ≤ (e * (coreN k s Lw * u) : ℕ) := by
  have h : (1 : ℤ) ≤ e * u := by exact_mod_cast Nat.mul_pos he hu
  unfold coreN; push_cast; nlinarith

theorem core_arith' {e u k s Lw r : ℕ} (he : 0 < e) (hu : 1 ≤ u) (hr : r ≤ k) {g : ℤ}
    (hg : g ≤ r * (e * (coreN k s Lw * u) : ℕ)) :
    g + 1 ≤ (e * (coreM k s Lw * u) : ℕ) ∧
      g + g + (e * (coreN k s Lw * u) : ℕ) ≤ (e * (coreB k s Lw * u) : ℕ) := by
  have h : (1 : ℤ) ≤ e * u := by exact_mod_cast Nat.mul_pos he hu
  have hr' : (r : ℤ) ≤ k := by exact_mod_cast hr
  have hn : (1 : ℤ) ≤ coreN k s Lw := by exact_mod_cast (show 1 ≤ coreN k s Lw by unfold coreN; omega)
  have hs : (0 : ℤ) ≤ s := by positivity
  unfold coreM coreB
  push_cast at hg ⊢
  generalize (coreN k s Lw : ℤ) = n at *
  generalize (e : ℤ) = e' at *
  generalize (u : ℤ) = u' at *
  have h2 : r * (e' * (n * u')) ≤ k * (e' * (n * u')) :=
    mul_le_mul_of_nonneg_right hr' (by nlinarith)
  constructor <;> nlinarith

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E} {k r n M : ℕ}

/-- The data at a good place. -/
structure Loc (C : S.Cov (S.un M) k) (n : ℕ) (Y : Fin r → S.GV k) (i : ι) where
  F : (S.V i).Frame fun j => Y j i
  Φ : (S.V i).AVH (S.W M) k (S.un n i)
  l : Fin k
  hg : F.g ≤ r * S.un n i
  bad : 16 * cnt (fun x => ¬ (S.V i).DV (S.un n i) (F.res (C.σ x i) - Φ.f x)) ≤
    Fintype.card (S.W M)
  hl : (S.V i).Ex 0 (F.res (Φ.f (S.secW n M (S.oneW n))) l)

theorem one_le_un {i : ι} (hu : 1 ≤ S.u i) (hn : 1 ≤ n) : (1 : ℤ) ≤ S.un n i := by
  exact_mod_cast Nat.mul_pos (S.P i).e_pos (Nat.mul_pos hn hu)

theorem nonempty_loc (C : S.Cov (S.un M) k) {Y : Fin r → S.GV k} {i : ι}
    (hY : ∀ j, C.Ker (Y j)) (hG : C.Good (S.un n) 32 Y i) (hb : (1 : ℤ) ≤ S.un n i)
    (hN : r * S.un n i + 1 ≤ (S.un M i : ℤ)) (hnM : n ≤ M) : Nonempty (Loc C n Y i) := by
  obtain ⟨F, hg, hdef⟩ := hG
  have hM : (1 : ℤ) ≤ S.un M i := hb.trans (un_le hnM i)
  obtain ⟨Φ, h1, h2⟩ := VF.exists_loc F (fun x => C.σ x i) (fun x => C.hσ x i) hb
    (N := S.un M i) (by omega) (C.hξ i) (fun j => (hY j i).1) (fun j => (hY j i).2)
    (fun x => rep (x i)) (fun x => (S.V i).mono ((VF.red_eq_iff (dot0 (C.hξ i) (C.hσ x i))
      (VF.rep_mem _)).1 (by rw [C.sec, VF.red_rep])) hM)
    (fun x y => (S.V i).mono (VF.rep_add (x i) (y i)) hM) hdef
  obtain ⟨l, hl⟩ := h2 (S.secW n M (S.oneW n)) fun h => (S.V i).not_one ((S.V i).of_sub
    ((S.V i).symm ((S.V i).trans ((S.V i).mono (secW_sub hnM _ i) hb)
      ((S.V i).mono (VF.rep_red (S.V i).one) hb))) h)
  exact ⟨⟨F, Φ, l, hg, h1, hl⟩⟩

namespace Loc
variable {C : S.Cov (S.un M) k} {Y : Fin r → S.GV k} {i : ι} (A : Loc C n Y i)

/-- The test vector. -/
def x : Fin k → (S.P i).L := A.F.res (A.Φ.f (S.secW n M (S.oneW n)))

/-- The initial forms. -/
def C₀ : Fin (r + 1) → Fin k → (S.P i).L := Fin.cons (A.F.form A.l) A.F.f

theorem dv_C₀ : ∀ j, (S.V i).DV 0 (A.C₀ j) := (S.V i).dv_cons A.F.hf (A.F.dv_form _)

theorem vol_C₀ : ¬ (S.V i).D (A.F.g + 1) (vol A.C₀ (Fin.cons A.x fun j => Y j i)) := by
  rw [C₀, VF.Frame.vol_form, x, VF.Frame.res_res]
  have := (S.V i).ex_mul A.F.hg A.hl
  rw [add_zero] at this
  exact this.2

/-- A bad shift. -/
def Bad (γ : S.W n) (h : S.W M) : Prop :=
  ¬ (S.V i).DV (S.un n i) (A.F.res (C.σ (S.secW n M γ + h) i) - A.Φ.f (S.secW n M γ + h)) ∨
    ¬ (S.V i).DV (S.un n i) (A.F.res (C.σ h i) - A.Φ.f h)

theorem cnt_bad (γ : S.W n) : cnt (A.Bad γ) ≤ 1 / 8 * Fintype.card (S.W M) := by
  have := cnt_or_le
    (fun h => ¬ (S.V i).DV (S.un n i) (A.F.res (C.σ (S.secW n M γ + h) i) - A.Φ.f (S.secW n M γ + h)))
    (fun h => ¬ (S.V i).DV (S.un n i) (A.F.res (C.σ h i) - A.Φ.f h))
  rw [cnt_shift (S.secW n M γ) fun h => ¬ (S.V i).DV (S.un n i) (A.F.res (C.σ h i) - A.Φ.f h)] at this
  have h2 := A.bad
  unfold Bad
  linarith

/-- The scalar homomorphism. -/
def ah (hp : Function.Injective fun i => (S.P i).p) (hnM : n ≤ M) {lam : Fin k → (S.P i).L}
    (hl : VF.LamOK A.F lam) : (S.V i).AH (S.W n) A.F.g (S.un n i) :=
  A.Φ.comp (S.secW n M) (secW_add hp hnM A.Φ) lam A.F.g hl.d'

end Loc
end Sys


theorem _root_.SumProduct.VF.AH.cast {L : Type} [Field L] {V : VF L} {G : Type} [AddCommGroup G]
    {a a' b : ℤ} (Φ : V.AH G a b) (h : a = a') : ∃ Φ' : V.AH G a' b, Φ'.f = Φ.f :=
  ⟨h ▸ Φ, by subst h; rfl⟩

theorem wt_ind {κ : Type*} (J : Finset κ) (w : κ → ℝ) (Q Q' : κ → Prop) [DecidablePred Q]
    (h : ∀ i ∈ J, Q i → Q' i) (hw : ∀ i, 0 ≤ w i)
    (h2 : ∑ i ∈ J, w i * ind (Q' i) ≤ 1 / 8 * ∑ i ∈ J, w i) :
    4 * ∑ i ∈ J with Q i, w i ≤ ∑ i ∈ J, w i := by
  have h3 : 0 ≤ ∑ i ∈ J, w i := sum_nonneg fun i _ => hw i
  suffices ∑ i ∈ J with Q i, w i ≤ ∑ i ∈ J, w i * ind (Q' i) by linarith
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  split_ifs with hq
  · rw [ind_pos (h i hi hq), mul_one]
  · exact mul_nonneg (hw i) (ind_nonneg _)

namespace Sys
variable {ι Ω E : Type} [CommRing E] [Fintype ι] [Fintype Ω] {S : Sys ι Ω E}

theorem Concl.mono {deg sz Lw : ℕ} {w₀ w₁ : ℝ} {bd bd' : ι → ℤ} (h : S.Concl deg sz Lw w₀ bd)
    (hw : w₁ ≤ w₀) (hb : ∀ i, bd i ≤ bd' i) : S.Concl deg sz Lw w₁ bd' :=
  let ⟨J, τ, v, h1, h2, h3⟩ := h
  ⟨J, τ, v, hw.trans h1, fun i hi => ⟨(h2 i hi).1, (h2 i hi).2.1, (h2 i hi).2.2.trans (hb i)⟩, h3⟩

/-- The hypotheses of the core argument. -/
structure CoreH (S : Sys ι Ω E) (β : ℝ) (k s Lw d : ℕ) : Prop where
  hd : ∀ i, (S.P i).d = d
  hp : Function.Injective fun i => (S.P i).p
  hu : ∀ i, 1 ≤ S.u i
  hk : 0 < k
  nc : S.NC β (S.un (coreM k s Lw))
  energy : S.energy (S.un (coreM k s Lw)) k β < 2
  hε : ∀ i, exp (-β * (s * S.w i)) ≤ coreEps k

theorem coreN_pos (k s Lw : ℕ) : 1 ≤ coreN k s Lw := by unfold coreN; omega

theorem coreN_le (k s Lw : ℕ) : coreN k s Lw ≤ coreM k s Lw := by
  unfold coreM; nlinarith

/-- **The core argument.** -/
theorem core [Nonempty Ω] {β : ℝ} {k s Lw d : ℕ} (H : S.CoreH β k s Lw d) :
    S.Concl (coreDeg k) (coreW k d) Lw (coreFrac k * S.wt univ)
      fun i => S.un (coreB k s Lw) i := by
  obtain ⟨C⟩ := exists_cov H.nc H.energy
  obtain ⟨r, Y, J, hr, hJ, hY, hgood⟩ := C.exists_frames (S.un (coreN k s Lw)) 32 (by norm_num) univ
  have hnM := coreN_le k s Lw
  have harith : ∀ i (g : ℤ), g ≤ r * S.un (coreN k s Lw) i →
      g + 1 ≤ S.un (coreM k s Lw) i ∧ g + g + S.un (coreN k s Lw) i ≤ S.un (coreB k s Lw) i :=
    fun i g hg => core_arith' (S.P i).e_pos (H.hu i) hr hg
  have hloc : ∀ i ∈ J, Nonempty (Loc C (coreN k s Lw) Y i) := fun i hi =>
    nonempty_loc C (fun j => (hY j).1) (hgood i hi) (one_le_un (H.hu i) (coreN_pos k s Lw))
      (harith i _ le_rfl).1 hnM
  let A : ∀ i ∈ J, Loc C (coreN k s Lw) Y i := fun i hi => (hloc i hi).some
  let g : ι → ℤ := fun i => if h : i ∈ J then (A i h).F.g else 0
  let x : S.GV k := fun i => if h : i ∈ J then (A i h).x else 0
  let C₀ : ∀ i, Fin (r + 1) → Fin k → (S.P i).L := fun i => if h : i ∈ J then (A i h).C₀ else 0
  have eg : ∀ i (h : i ∈ J), g i = (A i h).F.g := fun i h => dite_eq_left h
  have ex : ∀ i (h : i ∈ J), x i = (A i h).x := fun i h => dite_eq_left h
  have eC : ∀ i (h : i ∈ J), C₀ i = (A i h).C₀ := fun i h => dite_eq_left h
  have HS : S.SelH β (coreEps k) (S.un (coreM k s Lw)) (S.un s) J :=
    ⟨H.nc, fun i => by exact_mod_cast un_le (S := S) (Nat.le_add_left s _) i,
      fun i _ => by rw [un_mul_lp]; exact H.hε i, coreEps_nonneg k, coreEps_le k⟩
  obtain ⟨lam, hlam, J', hJ', hw, hok⟩ := exists_form HS ⟨0, H.hk⟩ hr Y (fun j => (hY j).2)
    (fun j i => ((hY j).1 i).1) x (fun i => by
      by_cases h : i ∈ J
      · rw [ex i h]; exact (A i h).F.dv_res ((A i h).Φ.mem _)
      · simp only [x, dite_eq_right h]; exact (S.V i).dv_zero _) g C₀ (fun i => by
      by_cases h : i ∈ J
      · rw [eC i h]; exact (A i h).dv_C₀
      · simp only [C₀, dite_eq_right h]; exact fun _ => (S.V i).dv_zero _)
    fun i h => by rw [eg i h, ex i h, eC i h]; exact (A i h).vol_C₀
  have hok' : ∀ i ∈ J', ∀ h : i ∈ J, VF.LamOK (A i h).F (lam i) := fun i hi _ => (hok i hi).1
  have hah : ∀ i, ∃ Φ : (S.V i).AH (S.W (coreN k s Lw)) (g i) (S.un (coreN k s Lw) i),
      ∀ hi : i ∈ J', Φ.f = fun γ => lam i ⬝ᵥ (A i (hJ' hi)).Φ.f (S.secW _ _ γ) := fun i => by
    by_cases hi : i ∈ J'
    · obtain ⟨Φ, hΦ⟩ := ((A i (hJ' hi)).ah H.hp hnM (hok' i hi (hJ' hi))).cast (eg i (hJ' hi)).symm
      exact ⟨Φ, fun _ => hΦ⟩
    · exact ⟨VF.AH.nil _ _ _ _, fun h => absurd h hi⟩
  choose Φ hΦ using hah
  let Q : S.W (coreN k s Lw) → S.W (coreM k s Lw) → ι → Prop := fun γ h i =>
    ∃ hi : i ∈ J, (A i hi).Bad γ h
  choose sh hsh using fun γ => exists_drop' J' S.w (Q γ) (1 / 8) (fun i hi =>
    (cnt_mono fun h ⟨_, hb⟩ => hb).trans ((A i (hJ' hi)).cnt_bad γ)) S.w_nonneg
  let z : S.W (coreN k s Lw) → S.GV k := fun γ => C.σ (S.secW _ _ γ + sh γ) - C.σ (sh γ)
  have hz : ∀ γ i, (S.V i).DV 0 (z γ i) := fun γ i => (S.V i).dv_sub (C.hσ _ i) (C.hσ _ i)
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    by_cases h : i ∈ J
    · rw [eg i h]; exact (A i h).F.g0
    · simp only [g, dite_eq_right h]; exact le_rfl
  have hgb : ∀ i, g i + g i + S.un (coreN k s Lw) i ≤ S.un (coreB k s Lw) i := fun i => by
    refine (harith i _ ?_).2
    by_cases h : i ∈ J
    · rw [eg i h]; exact (A i h).hg
    · simp only [g, dite_eq_right h]; positivity
  refine (endgame H.hd H.hp H.hu g (fun i => 1 + (2 * k + 2 : ℕ) * S.un s i) hg0 Φ
    (fun γ i => lam i ⬝ᵥ z γ i) (fun γ => hlam 2 (z γ) ((C.rσ _).sub (C.rσ _))) J'
    (fun i hi γ => ?_) (fun γ => ?_) (S.oneW _) (fun i hi => ?_)
    fun i _ => core_arith (S.P i).e_pos (H.hu i)).mono ?_ hgb
  · rw [eg i (hJ' hi)]
    simpa using (hok' i hi (hJ' hi)).d' 0 _ (hz γ i)
  · refine wt_ind J' S.w (fun i => ¬ (S.V i).D (g i + S.un (coreN k s Lw) i)
      (lam i ⬝ᵥ z γ i - (Φ i).f γ)) (Q γ (sh γ)) (fun i hi hq => ⟨hJ' hi, by
        by_contra hc
        obtain ⟨c1, c2⟩ := not_or.1 hc
        rw [not_not] at c1 c2
        apply hq
        rw [hΦ i hi, eg i (hJ' hi)]
        exact (hok' i hi (hJ' hi)).lift _ (fun h => C.σ h i) _ _ c1 c2⟩) S.w_nonneg (hsh γ)
  · rw [hΦ i hi, eg i (hJ' hi)]
    intro hd
    have h1 := (hok i hi).2
    rw [eg i (hJ' hi), ex i (hJ' hi), add_assoc] at h1
    exact h1 ((S.V i).of_sub ((hok' i hi (hJ' hi)).res _ _) hd)
  · rw [coreEps_mul] at hw
    unfold coreFrac
    linarith

end Sys

end

end SumProduct
