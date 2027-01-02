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

public import SuperApproximation.Calculus.Spread
public import SuperApproximation.Adjoint.Good

/-!
# Spanning by brackets on the components
-/

@[expose] public section

set_option linter.all false

namespace Calculus.Ad

open Finset Matrix
open Shared (QMat QVec PMat toP IntM IntV LieModel pexp plog adWords)
open Calculus.LieLat (Gen brSum Spreads Fam)
open scoped NumberField

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-! ### Over `ℚ` -/

variable (𝔤 : LieModel) in
/-- The operator `ad (f (R-1)) ⋯ ad (f 0)`. -/
def chW {R : ℕ} (f : Fin R → QVec 𝔤.D) : QMat 𝔤.D := (List.ofFn fun l => 𝔤.ad (f l.rev)).prod

variable (𝔤 : LieModel) in
/-- The matrix units of all factors. -/
abbrev Atom : Type := Σ i : Fin 𝔤.r, Fin (frame i).n × Fin (frame i).n

variable {𝔤}

def Atom.u (t : Atom 𝔤) : QMat 𝔤.D := (frame t.1).u t.2.1 t.2.2

variable (𝔤 : LieModel) in
/-- A fixed family of chains through which every matrix unit factors. -/
structure Dec where
  R : ℕ
  J : ℕ
  f : Fin J → Fin R → QVec 𝔤.D
  w : Atom 𝔤 → Fin J → QVec 𝔤.D
  spec : ∀ t, ∑ j, 𝔤.ad (w t j) * chW 𝔤 (f j) = t.u

theorem exists_dec_one {R : ℕ}
    (h : ∀ y : QMat 𝔤.D, (∀ i a, y * 𝔤.sc i a = 𝔤.sc i a * y) →
      y ∈ Submodule.span ℚ (adWords 𝔤.ad (R + 1)))
    {y : QMat 𝔤.D} (hy : y ∈ 𝔤.E) :
    ∃ (J : ℕ) (w : Fin J → QVec 𝔤.D) (f : Fin J → Fin R → QVec 𝔤.D),
      ∑ k, 𝔤.ad (w k) * chW 𝔤 (f k) = y := by
  obtain ⟨J, c, v, hv, hs⟩ := exists_comb (h y hy)
  choose x hx using hv
  refine ⟨J, fun k => c k • x k 0, fun k l => x k l.rev.succ, ?_⟩
  rw [← hs]
  refine sum_congr rfl fun k _ => ?_
  rw [hx, List.ofFn_succ, List.prod_cons, map_smul, smul_mul_assoc]
  simp [chW]

theorem exists_dec_fin {R : ℕ}
    (h : ∀ y : QMat 𝔤.D, (∀ i a, y * 𝔤.sc i a = 𝔤.sc i a * y) →
      y ∈ Submodule.span ℚ (adWords 𝔤.ad (R + 1))) (S : Finset (Atom 𝔤)) :
    ∃ (J : ℕ) (f : Fin J → Fin R → QVec 𝔤.D) (w : Atom 𝔤 → Fin J → QVec 𝔤.D),
      ∀ t ∈ S, ∑ j, 𝔤.ad (w t j) * chW 𝔤 (f j) = t.u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun _ => Fin.elim0, by simp⟩
  | insert t S ht ih =>
    obtain ⟨J, f, w, hw⟩ := ih
    obtain ⟨J', w', f', hw'⟩ := exists_dec_one h (y := t.u) ((frame t.1).u_mem _ _)
    refine ⟨J + J', Fin.append f f', fun t' => if t' = t then Fin.append 0 w' else
      Fin.append (w t') 0, fun t' ht' => ?_⟩
    by_cases e : t' = t
    · subst e; simpa [Fin.sum_univ_add] using hw'
    · simpa [e, Fin.sum_univ_add] using hw t' ((mem_insert.1 ht').resolve_left e)

variable (𝔤 : LieModel) in
theorem nonempty_dec : Nonempty (Dec 𝔤) := by
  obtain ⟨R, hR, h⟩ := 𝔤.gen_ad
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  obtain ⟨J, f, w, hw⟩ := exists_dec_fin h univ
  exact ⟨⟨R, J, f, w, fun t => hw t (mem_univ t)⟩⟩

variable (𝔤 : LieModel) in
def dec : Dec 𝔤 := (nonempty_dec 𝔤).some

/-! ### Over `ℚ_p` -/

variable {p : ℕ} [hp : Fact p.Prime]

theorem chain_chW {R : ℕ} (f : Fin R → QVec 𝔤.D) {X : PMat p 𝔤.D} (hX : X ∈ Vq p 𝔤) :
    chain (ext0 fun l => tp p (𝔤.ad (f l))) X R = apq p 𝔤 (tp p (chW 𝔤 f)) X := by
  induction R with
  | zero => simp [chain, chW, apq_one hX]
  | succ R ih =>
    have e1 : ∀ l ≤ R, chain (ext0 fun l => tp p (𝔤.ad (f l))) X l =
        chain (ext0 fun l => tp p (𝔤.ad (f (Fin.castSucc l)))) X l := by
      intro l hl
      induction l with
      | zero => rfl
      | succ l ih =>
        rw [chain, chain, ih (by omega)]
        simp only [ext0, dite_eq_left (show l < R by omega), dite_eq_left (show l < R + 1 by omega)]
        rfl
    rw [chain, e1 R le_rfl, ih, ext0, dite_eq_left R.lt_succ_self,
      show chW 𝔤 f = 𝔤.ad (f (Fin.last R)) * chW 𝔤 fun l => f l.castSucc by
        rw [chW, List.ofFn_succ, List.prod_cons]; simp [chW, Fin.rev_succ],
      map_mul, apq_mul, apq_eq_br (X := tp p (𝔤.ad _)) (by rw [← adq_vp]; exact adq_mem _)
        (apq_mem _ _)]
    rfl

theorem chain_sc_left {D : ℕ} (f : ℕ → PMat p D) (i : ℤ) (x : PMat p D) (l : ℕ) :
    chain (fun l => sc i (f l)) x l = sc (l * i) (chain f x l) := by
  induction l with
  | zero => simp [chain]
  | succ l ih =>
    rw [chain, chain, ih, br_sc_left, br_sc_right, sc_sc]; congr 1; push_cast; ring

theorem chain_congr {D : ℕ} {f g : ℕ → PMat p D} (x : PMat p D) (l : ℕ) (h : ∀ k < l, f k = g k) :
    chain f x l = chain g x l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [chain, chain, ih fun k hk => h k (by omega), h l (by omega)]

theorem chain_mem_Vq {f : ℕ → PMat p 𝔤.D} {x : PMat p 𝔤.D} (hx : x ∈ Vq p 𝔤) (l : ℕ)
    (hf : ∀ k < l, f k ∈ Vq p 𝔤) : chain f x l ∈ Vq p 𝔤 := by
  induction l with
  | zero => exact hx
  | succ l ih => exact Vq_lie _ (hf l (by omega)) _ (ih fun k hk => hf k (by omega))

theorem chain_mem_V {κ : Comp p 𝔤} {f : ℕ → PMat p 𝔤.D} {x : PMat p 𝔤.D} (hx : x ∈ κ.V) (l : ℕ)
    (hf : ∀ k < l, f k ∈ Vq p 𝔤) : chain f x l ∈ κ.V := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    have := ih fun k hk => hf k (by omega)
    rw [chain, Comp.mem_V]
    refine ⟨Vq_lie _ (hf l (by omega)) _ (Comp.V_Vq this), ?_⟩
    rw [Comp.e_br' (hf l (by omega)), Comp.e_fix this]

theorem chain_loc {κ : Comp p 𝔤} {f : ℕ → PMat p 𝔤.D} {x : PMat p 𝔤.D} (hx : x ∈ κ.V) (l : ℕ)
    (hf : ∀ k < l, f k ∈ Vq p 𝔤) : chain (fun k => κ.e * f k) x l = chain f x l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hf' : ∀ k < l, f k ∈ Vq p 𝔤 := fun k hk => hf k (by omega)
    rw [chain, chain, ih hf', ← Comp.e_br (Comp.V_Vq (chain_mem_V hx l hf')),
      Comp.e_br' (hf l (by omega)), Comp.e_fix (chain_mem_V hx l hf')]

theorem tp_ad_mem (x : QVec 𝔤.D) : tp p (𝔤.ad x) ∈ Vq p 𝔤 := by rw [← adq_vp]; exact adq_mem _

theorem ext0_mem {D : ℕ} {R : ℕ} (W : PMat p D → Prop) (h0 : W 0) {f : Fin R → PMat p D}
    (hf : ∀ l, W (f l)) (l : ℕ) : W (ext0 f l) := by
  unfold ext0; split_ifs
  exacts [hf _, h0]

theorem ext0_fin {D : ℕ} {R : ℕ} (f : Fin R → PMat p D) (l : Fin R) : ext0 f l = f l := dite_eq_left l.2

theorem br_sum_left {D : ℕ} {ι : Type*} (S : Finset ι) (f : ι → PMat p D) (y : PMat p D) :
    br (∑ a ∈ S, f a) y = ∑ a ∈ S, br (f a) y := by
  simp [br, sum_mul, mul_sum]

open Calculus.Ad.Comp

/-- The fixed chains over `ℚ_p`. -/
def Dec.ch (Dc : Dec 𝔤) (X : PMat p 𝔤.D) (j : Fin Dc.J) : PMat p 𝔤.D :=
  chain (ext0 fun l => tp p (𝔤.ad (Dc.f j l))) X Dc.R

/-- The coefficients for the fixed chains. -/
def Dec.co (Dc : Dec 𝔤) (κ : Comp p 𝔤) (s : Fin κ.F.n → Fin κ.F.n → PMat p 𝔤.D) (j : Fin Dc.J) :
    PMat p 𝔤.D := -∑ a, ∑ c, s a c * tp p (𝔤.ad (Dc.w ⟨κ.i, a, c⟩ j))

theorem Dec.cf_mul_b (Dc : Dec 𝔤) (κ : Comp p 𝔤) {X : PMat p 𝔤.D} (hX : X ∈ κ.V)
    (a c : Fin κ.F.n) :
    κ.cf c X * κ.b a = ∑ j, br (tp p (𝔤.ad (Dc.w ⟨κ.i, a, c⟩ j))) (Dc.ch X j) := by
  rw [← κ.apq_u, Comp.u, apq_mul, apq_e (apq_mem _ _), κ.proj_apq (tp_mem_Env (κ.F.u_mem a c))
    (V_Vq hX), e_fix hX, show κ.F.u a c = Atom.u ⟨κ.i, a, c⟩ from rfl, ← Dc.spec, map_sum, apq_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, apq_mul, Dec.ch, chain_chW _ (V_Vq hX), apq_eq_br (tp_ad_mem _) (apq_mem _ _)]

/-- The expansion of an operator on a component through the fixed chains. -/
theorem Dec.expand (Dc : Dec 𝔤) (κ : Comp p 𝔤) {s : Fin κ.F.n → Fin κ.F.n → PMat p 𝔤.D}
    (hs : ∀ a c, κ.Loc (s a c)) {X : PMat p 𝔤.D} (hX : X ∈ κ.V) :
    brSum (Dc.ch X) (Dc.co κ s) = ∑ a, ∑ c, s a c * (κ.cf c X * κ.b a) := by
  have h2 : ∀ j, Dc.ch X j ∈ Vq p 𝔤 := fun j => by
    rw [Dec.ch, chain_chW _ (V_Vq hX)]; exact apq_mem _ _
  have h3 : ∀ j, br (Dc.ch X j) (Dc.co κ s j) = ∑ a, ∑ c,
      s a c * br (tp p (𝔤.ad (Dc.w ⟨κ.i, a, c⟩ j))) (Dc.ch X j) := fun j => by
    rw [br_swap, Dec.co, show ∀ u v : PMat p 𝔤.D, -br (-u) v = br u v from fun u v => by
      simp [br]; abel, br_sum_left]
    refine sum_congr rfl fun a _ => ?_
    rw [br_sum_left]
    exact sum_congr rfl fun c _ => br_loc_left (hs a c) (h2 j)
  simp only [brSum, h3, Dc.cf_mul_b κ hX, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

/-! ### Bounds -/

/-- Bounds on the fixed chains. -/
structure Dec.Bd (Dc : Dec 𝔤) (c : ℕ) (p : ℕ) [Fact p.Prime] : Prop where
  f : ∀ j l, Dp (-c) (tp p (𝔤.ad (Dc.f j l)))
  w : ∀ t j, Dp (-c) (tp p (𝔤.ad (Dc.w t j)))

theorem Dec.unif (Dc : Dec 𝔤) : Unif fun c p _ => Dc.Bd c p :=
  ((Unif.all fun j => Unif.all fun l => unif_mat (𝔤.ad (Dc.f j l))).and
    (Unif.all fun t => Unif.all fun j => unif_mat (𝔤.ad (Dc.w t j)))).imp
    fun _ _ _ h => ⟨h.1, h.2⟩

/-- The uniform losses on the components of `𝔤` at `p`. -/
structure Good (𝔤 : LieModel) (c : ℕ) (p : ℕ) [Fact p.Prime] : Prop where
  e : ∀ κ : Comp p 𝔤, Dp (-c) κ.e
  un : ∀ (i : ℤ) X, Dp i X → Dv (i - c) (unq p 𝔤 X)
  act : ∀ (i j : ℤ) y X, Dp i y → Dp j X → Dp (i + j - c) (apq p 𝔤 y X)
  inv : ∀ (κ : Comp p 𝔤) (i : ℤ) z, κ.Loc z → ¬ Dp (i + 1) z →
    ∃ w, κ.Loc w ∧ z * w = κ.e ∧ Dp (-i - c) w
  coord : ∀ i (j : ℤ) z, z ∈ Zq p 𝔤 i → Dp j z → ∃ r : KI (𝔤.K i) → ℚ_[p],
    (∀ l, Ds (j - c) (r l)) ∧ ∑ l, r l • tp p (𝔤.sc i (ob (𝔤.K i) l)) = z
  move : ∀ (κ : Comp p 𝔤) (i j : ℤ) X Y, X ∈ κ.lat.F i → X ∉ κ.lat.F (i + 1) → Y ∈ κ.lat.F j →
    ∃ y, κ.Op y ∧ Dp (j - i - c) y ∧ apq p 𝔤 y X = Y
  gen : ∀ κ : Comp p 𝔤, ∃ f : Fin (dec 𝔤).J → PMat p 𝔤.D, κ.lat.Fam 0 f ∧ κ.lat.Gen (brSum f) 0 c
  spread : ∀ κ : Comp p 𝔤, ∃ f : Fin (dec 𝔤).J → Fin (dec 𝔤).R → PMat p 𝔤.D,
    (∀ j l, f j l ∈ κ.lat.F 0) ∧ κ.lat.Spreads f c

/-- The core estimate. -/
theorem Raw.expand {c : ℕ} (h : Raw 𝔤 c p) (hD : (dec 𝔤).Bd c p) (κ : Comp p 𝔤) {i j : ℤ}
    {X Y : PMat p 𝔤.D} (hX : X ∈ κ.lat.F i) (hX' : X ∉ κ.lat.F (i + 1)) (hY : Y ∈ κ.lat.F j) :
    ∃ z : Fin (dec 𝔤).J → PMat p 𝔤.D, κ.lat.Fam (j - i - 9 * c - 1) z ∧
      brSum ((dec 𝔤).ch X) z = Y := by
  obtain ⟨s, hs, hsd, hsY⟩ := h.exists_move κ hX hX' hY
  refine ⟨(dec 𝔤).co κ s, fun k => neg_mem (sum_mem fun a _ => sum_mem fun c' _ =>
    mk_F ((hs a c').act (tp_ad_mem _)) ((hsd a c').mul (hD.w ⟨κ.i, a, c'⟩ k)) (by omega)), ?_⟩
  rw [(dec 𝔤).expand κ hs (F_V hX), hsY]

/-- The fixed chains on a component, made integral. -/
def chn (c : ℕ) (κ : Comp p 𝔤) (j : Fin (dec 𝔤).J) (l : Fin (dec 𝔤).R) : PMat p 𝔤.D :=
  sc (c + c) (κ.e * tp p (𝔤.ad ((dec 𝔤).f j l)))

theorem chain_chn (c : ℕ) (κ : Comp p 𝔤) (j : Fin (dec 𝔤).J) {X : PMat p 𝔤.D} (hX : X ∈ κ.V) :
    chain (ext0 (chn c κ j)) X (dec 𝔤).R = sc ((dec 𝔤).R * (c + c))
      ((dec 𝔤).ch X j) := by
  rw [chain_congr X _ (g := fun l => sc (c + c) (κ.e * ext0 (fun l => tp p (𝔤.ad ((dec 𝔤).f j l))) l))
    fun k hk => by simp only [ext0, dite_eq_left hk, chn], chain_sc_left, Dec.ch,
    chain_loc hX _ fun k _ => ext0_mem (· ∈ Vq p 𝔤) (zero_mem (Vq p 𝔤)) (fun l => tp_ad_mem _) k]

theorem Raw.chn_mem {c : ℕ} (h : Raw 𝔤 c p) (hD : (dec 𝔤).Bd c p) (κ : Comp p 𝔤) (j l) :
    chn c κ j l ∈ κ.lat.F 0 :=
  mk_F (sc_mem_sub (κ.proj_mem (tp_ad_mem _)) _) (dp_sc.2 ((h.e κ).mul (hD.f j l))) (by omega)

theorem gen_mono {κ : Comp p 𝔤} {J : Type*} [Fintype J] {f : J → PMat p 𝔤.D} {s χ χ' : ℤ}
    (h : κ.lat.Gen (brSum f) s χ) (hχ : χ ≤ χ') : κ.lat.Gen (brSum f) s χ' :=
  fun t ht => h t (LieLat.F_le ht (by omega))

theorem unif_good (𝔤 : LieModel) : Unif fun c p _ => Good 𝔤 c p := by
  refine ((unif_raw 𝔤).and (dec 𝔤).unif).scale (20 + 2 * (dec 𝔤).R) 2 fun c c' p _ hc ⟨h, hD⟩ => ?_
  have hc' : (20 * c + (dec 𝔤).R * (c + c) + 2 : ℤ) ≤ c' := by
    have : 20 * c + (dec 𝔤).R * (c + c) + 2 ≤ c' := by nlinarith
    exact_mod_cast this
  have hR : (0 : ℤ) ≤ (dec 𝔤).R * (c + c) := by positivity
  have hsp : ∀ κ : Comp p 𝔤, κ.lat.Spreads (chn c κ) c' := fun κ X hX hX' => by
    have : κ.lat.Gen (brSum ((dec 𝔤).ch X))
        0 (9 * c + 1) := fun t ht => by
      obtain ⟨z, hz, rfl⟩ := h.expand hD κ hX hX' ht
      exact ⟨z, hz.le (by omega), rfl⟩
    simp only [chain_chn c κ _ (F_V hX)]
    exact gen_mono (this.brSum_scale _) (by omega)
  refine ⟨fun κ => (h.e κ).mono (by omega), fun i X hX => (h.un i X hX).mono (by omega),
    fun i j y X hy hX => (h.act hy hX).mono (by omega), fun κ i z hz hi => ?_,
    fun i j z hz hj => ?_, fun κ i j X Y hX hX' hY => ?_, fun κ => ?_,
    fun κ => ⟨chn c κ, h.chn_mem hD κ, hsp κ⟩⟩
  · obtain ⟨w, hw, h1, h2⟩ := h.inv κ hz hi
    exact ⟨w, hw, h1, h2.mono (by omega)⟩
  · rw [Zq_eq] at hz
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨r, hr, hrx⟩ := (h.bd i).coord x hj
    exact ⟨r, fun l => (hr l).mono (by omega), hrx⟩
  · obtain ⟨s, hs, hsd, hsY⟩ := h.exists_move κ hX hX' hY
    exact ⟨_, op_opOf hs, Dp.sum fun a _ => Dp.sum fun c' _ => (hsd a c').mul' (h.u κ a c')
      (by omega), by rw [apq_opOf hs, hsY]⟩
  · let a : Fin κ.F.n := ⟨0, κ.F.n_pos⟩
    obtain ⟨v, -, hv, hv'⟩ := exists_dp_val (h.b κ a) (b_ne a)
    have hX : sc (-v) (κ.b a) ∈ κ.lat.F 0 :=
      mk_F (sc_mem_sub (κ.b_mem a) _) (dp_sc.2 hv) (by omega)
    have hX' : sc (-v) (κ.b a) ∉ κ.lat.F 1 := fun h1 => hv' (dp_of_sc (F_dp h1) (by omega))
    exact ⟨_, fun j => LieLat.chain_mem (ext0_mem (· ∈ κ.lat.F 0) (zero_mem (κ.lat.F 0))
      (h.chn_mem hD κ j)) hX _, hsp κ _ hX hX'⟩

namespace Good
variable {c : ℕ} (G : Good 𝔤 c p) (κ : Comp p 𝔤) {i j : ℤ} {X z w : PMat p 𝔤.D}
include G

theorem proj (hX : X ∈ Vq p 𝔤) (hd : Dp i X) : κ.e * X ∈ κ.lat.F (i - c) :=
  mk_F (κ.proj_mem hX) ((G.e κ).mul hd) (by omega)

theorem proj' (hX : X ∈ Vq p 𝔤) (hd : Dp (j + c) X) : κ.e * X ∈ κ.lat.F j :=
  LieLat.F_le (G.proj κ hX hd) (by omega)

/-- Divide by a local scalar. -/
theorem div (hz : κ.Loc z) (hi : ¬ Dp (i + 1) z) (hX : κ.e * X = X) (hd : Dp (i + j + c) (z * X)) :
    Dp j X := by
  obtain ⟨w, hw, h1, h2⟩ := G.inv κ i z hz hi
  have := h2.mul' hd (k := j) (by omega)
  rwa [← mul_assoc, hw.comm' hz, h1, hX] at this

/-- Every element of depth `i + c` is `z` times an integral element. -/
theorem exists_div (hz : κ.Loc z) (hi : ¬ Dp (i + 1) z) (hX : X ∈ κ.lat.F (i + j + c)) :
    ∃ Y ∈ κ.lat.F j, z * Y = X := by
  obtain ⟨w, hw, h1, h2⟩ := G.inv κ i z hz hi
  exact ⟨w * X, hw.mul_F h2 hX (by omega), by rw [← mul_assoc, h1, e_fix (F_V hX)]⟩

theorem act' {y : PMat p 𝔤.D} (hy : y ∈ Env p 𝔤) (hyd : Dp i y) (hX : X ∈ κ.lat.F j) :
    apq p 𝔤 y X ∈ κ.lat.F (i + j - c) := mem_F.2 ⟨κ.apq_mem_V hy (F_V hX), G.act _ _ _ _ hyd (F_dp hX)⟩

end Good

end

end Calculus.Ad
