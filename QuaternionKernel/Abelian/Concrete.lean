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

public import QuaternionKernel.Abelian.Combined
public import QuaternionKernel.Abelian.Bridge
public import QuaternionKernel.Abelian.Exist
public import QuaternionKernel.Abelian.Lev
public import QuaternionKernel.Local.Adic

/-!
# The abelian window for the completion of a quaternion group
-/

@[expose] public section

namespace QuaternionKernel.Abelian

open NumberField Finset

noncomputable section

variable {Z : Setup}

/-- The extension underlying a completion. -/
abbrev extOf (X : Completion Z) (hc : IsCompact (X.C : Set X.E)) : Ext where
  A := X.A
  E := X.E
  θ := X.θ
  surjective_θ := X.surjective_θ
  compact_C := hc
  basisE := X.basisE

/-- An identification `G_v ≃* SL₂(k_v)` matching `K_v(n)` with `K(n)`. -/
structure Spl (Z : Setup) (v : Place Z.k) where
  e : Z.Gv v ≃* Local.G (Kv v)
  mem : ∀ n g, e g ∈ Local.cong (Kv v) n ↔ Z.InK v n g

theorem exists_lev_of_open {X : Completion Z} {O : Subgroup X.E} (hO : IsOpen (O : Set X.E)) :
    ∃ M : Z.Lev, ∀ a : X.A, (∀ v : Z.Out, Z.InKl v.1 M (X.comp v a)) → a ∈ O.map X.θ :=
  (X.basisA _).1 ((X.isOpenMap_θ _ hO).mem_nhds ⟨1, O.one_mem, map_one _⟩)

theorem rc_cast_ne_zero {v : Place Z.k} {l : ℕ} [hl : Fact l.Prime]
    (h : (l : 𝓞 Z.k) ∉ v.asIdeal) : (Local.rc (Kv v) : ZMod l) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hl.out (Fact.out : (Local.rc (Kv v)).Prime)).1 hd
  exact h ((Local.rc_dvd_iff v).1 (this ▸ dvd_rfl))

theorem ceil_sqrt_le (R : ℝ) (hR : 4 ≤ R) : ((⌈Real.sqrt R⌉₊ : ℕ) : ℝ) ≤ R := by
  have h1 : 2 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := Real.mul_self_sqrt (show 0 ≤ R by linarith)
  have h3 := Nat.ceil_lt_add_one (Real.sqrt_nonneg R)
  nlinarith

variable {hK : KApi Z} {X : Completion Z} {hc : IsCompact (X.C : Set X.E)}

/-- The embedding `SL₂(k_v) → G(A_S)`. -/
def emb (X : Completion Z) (v : Z.Out) (P : Spl Z v.1) : Local.G (Kv v.1) →* X.A :=
  (X.incl v).comp P.e.symm.toMonoidHom

theorem emb_e (v : Z.Out) (P : Spl Z v.1) (g : Z.Gv v.1) : emb X v P (P.e g) = X.incl v g := by
  simp [emb]

theorem inK_symm {v : Place Z.k} (P : Spl Z v) {n : ℕ} {g : Local.G (Kv v)} :
    Z.InK v n (P.e.symm g) ↔ g ∈ Local.cong (Kv v) n := by
  rw [← P.mem, MulEquiv.apply_symm_apply]

theorem eq_emb_mul_away (v : Z.Out) (P : Spl Z v.1) (a : X.A) :
    a = emb X v P (P.e (X.comp v a)) * away X v a := by
  rw [emb_e]; exact eq_incl_mul_away v a

theorem amb_of (v : Z.Out) (P : Spl Z v.1) (h2 : Local.rc (Kv v.1) ≠ 2) :
    Amb (locOf (Kv v.1) h2) (emb X v P) (K0 hK X) (K0 hK X ⊓ (X.comp v).ker) :=
  ⟨inf_le_left, fun _ hg => incl_mem_Kf ((inK_symm P).2 hg),
    fun a ha => ⟨_, (P.mem 0 _).2 (ha v), _, ⟨away_mem_Kf v fun w _ => ha w, comp_away v a⟩,
      eq_emb_mul_away v P a⟩,
    fun _ hr _ => commute_incl _ hr.2⟩

variable {l : ℕ} [Fact l.Prime]

/-- The places moving some character `C → 𝔽_l`. -/
def Mov (X : Completion Z) (hc : IsCompact (X.C : Set X.E)) (l : ℕ) [Fact l.Prime] :
    Set (Place Z.k) :=
  {w | ∃ v : Z.Out, v.1 = w ∧ ∃ (g : Z.Gv v.1) (y : W (extOf X hc) l),
    repA (extOf X hc) l (X.incl v g) y ≠ y}

theorem inZ_of_not_mov {v : Z.Out} (h : v.1 ∉ Mov X hc l) (g : Z.Gv v.1) :
    ∃ e : X.E, X.θ e = X.incl v g ∧ ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ ∈ layer (extOf X hc) l :=
  exists_lift_centralizing (X := extOf X hc) fun y => by
    by_contra hne; exact h ⟨v, rfl, g, y, hne⟩

/-- A moving place with its data. -/
structure Pt (hK : KApi Z) (X : Completion Z) (hc : IsCompact (X.C : Set X.E)) (l : ℕ)
    [Fact l.Prime] (w : Place Z.k) where
  out : w ∉ Z.S
  P : Spl Z w
  h2 : Local.rc (Kv w) ≠ 2
  hl : (l : 𝓞 Z.k) ∉ w.asIdeal
  s : Seed (locOf (Kv w) h2) (emb X ⟨w, out⟩ P) (repA (extOf X hc) l)

variable {w : Place Z.k}

/-- The site of a moving place. -/
abbrev Pt.site (t : Pt hK X hc l w) : Site (extOf X hc) l (K0 hK X) where
  K := Kv w
  H := Local.G (Kv w)
  L := locOf (Kv w) t.h2
  ι := emb X ⟨w, t.out⟩ t.P
  R := K0 hK X ⊓ (X.comp ⟨w, t.out⟩).ker
  amb := amb_of ⟨w, t.out⟩ t.P t.h2
  hp := rc_cast_ne_zero t.hl
  s := t.s

theorem nonempty_seed (hK : KApi Z) (v : Z.Out) (P : Spl Z v.1) (h2 : Local.rc (Kv v.1) ≠ 2)
    (hm : v.1 ∈ Mov X hc l) :
    Nonempty (Seed (locOf (Kv v.1) h2) (emb X v P) (repA (extOf X hc) l)) := by
  obtain ⟨v', hv, g, y, hg⟩ := hm
  obtain rfl : v = v' := Subtype.ext hv.symm
  have hsm : ∀ y : W (extOf X hc) l, ∃ m : ℕ, ∀ g ∈ Local.cong (Kv v.1) (m + 1),
      repA (extOf X hc) l (emb X v P g) y = y := fun y => by
    obtain ⟨O, hO, -, hfix⟩ := exists_open_fix y
    obtain ⟨M, hM⟩ := exists_lev_of_open hO
    refine ⟨expo v.1 M.1, fun g hg => ?_⟩
    obtain ⟨e, he, he'⟩ := hM _ (incl_mem_Kf (hK := hK) (f := fun w => expo w M.1)
      ((inK_symm P).2 (Local.cong_anti (Nat.le_succ _) hg)))
    have := hfix e he
    rw [he'] at this
    exact this
  exact exists_seed (L := locOf _ h2) (ι := emb X v P) (g := P.e g) hsm (by rwa [emb_e])

theorem Pt.shallow (t : Pt hK X hc l w) {a : X.A} (ha : a ∈ K0 hK X)
    (hs : (locOf (Kv w) t.h2).Shallow (t.P.e (X.comp ⟨w, t.out⟩ a))) : t.site.Shallow a :=
  ⟨_, _, ⟨away_mem_Kf ⟨w, t.out⟩ fun w _ => ha w, comp_away ⟨w, t.out⟩ a⟩, hs,
    eq_emb_mul_away ⟨w, t.out⟩ t.P a⟩

variable {Qv : Finset (Place Z.k)}

/-- The largest exponent of `M` at a place of `Qv`. -/
def base (M : Z.Lev) (Qv : Finset (Place Z.k)) : ℕ := Qv.sup fun v => expo v M.1

/-- The level `mfix ∏_{v ∈ Qv} v ^ (base M Qv + n)`. -/
def levAt (M : Z.Lev) (hQ : ∀ v ∈ Qv, v ∉ Z.S) (n : ℕ) : Z.Lev :=
  levMul (strip M Qv) (levOf Qv hQ fun _ => base M Qv + n)

open Classical in
theorem expo_levAt (M : Z.Lev) (hQ : ∀ v ∈ Qv, v ∉ Z.S) (n : ℕ) (v : Place Z.k) :
    expo v (levAt M hQ n).1 = if v ∈ Qv then base M Qv + n else expo v M.1 := by
  rw [levAt, expo_levMul, expo_strip, levOf, expo_ppow]
  split_ifs <;> simp

theorem le_expo_levAt (M : Z.Lev) (hQ : ∀ v ∈ Qv, v ∉ Z.S) (n : ℕ) (v : Place Z.k) :
    expo v M.1 ≤ expo v (levAt M hQ n).1 := by
  classical
  rw [expo_levAt]
  split_ifs with hv
  · exact (le_sup (f := fun v => expo v M.1) hv).trans (Nat.le_add_right _ _)
  · exact le_rfl

theorem Pt.split_levAt {M : Z.Lev} {hQ : ∀ v ∈ Qv, v ∉ Z.S} {v : Qv} (t : Pt hK X hc l v.1)
    {n : ℕ} {a : X.A} (ha : ∀ w : Z.Out, Z.InKl w.1 (levAt M hQ n) (X.comp w a)) :
    ∃ g ∈ t.site.L.C n, ∃ u ∈ KM hK X M ⊓ t.site.R, a = t.site.ι g * u := by
  classical
  have h1 : n ≤ expo v.1 (levAt M hQ n).1 := by
    rw [expo_levAt, ite_eq_left v.2]; exact Nat.le_add_left _ _
  exact ⟨_, (t.P.mem n _).2 (inK_anti h1 (ha ⟨v.1, t.out⟩)), _,
    ⟨away_mem_Kf ⟨v.1, t.out⟩ fun w _ => inK_anti (le_expo_levAt M hQ n w.1) (ha w),
      away_mem_Kf (f := fun _ => 0) ⟨v.1, t.out⟩ fun w _ => inK_anti (Nat.zero_le _) (ha w),
      comp_away ⟨v.1, t.out⟩ a⟩, eq_emb_mul_away ⟨v.1, t.out⟩ t.P a⟩

theorem dvd_levAt (M : Z.Lev) (hQ : ∀ v ∈ Qv, v ∉ Z.S) {n : ℕ} (hn : 1 ≤ n) :
    (strip M Qv).1 * ppow Qv (fun _ => 1) ∣ (levAt M hQ n).1 :=
  mul_dvd_mul_left _ (dvd_ppow fun _ _ => hn.trans (Nat.le_add_left _ _))

theorem one_le_prod_nm (Qv : Finset (Place Z.k)) :
    (1 : ℝ) ≤ ((∏ v ∈ Qv, Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt (prod_pos fun v _ =>
    zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))

/-- The levels attached to `M`. -/
abbrev levels (t : ∀ v : Qv, Pt hK X hc l v.1) (hQ : ∀ v ∈ Qv, v ∉ Z.S) {U : Subgroup X.A}
    (M : Z.Lev) (hM : ∀ a : X.A, (∀ v : Z.Out, Z.InKl v.1 M (X.comp v a)) → a ∈ U) :
    Levels (fun v => (t v).site) U Z.Lev where
  mfix := strip M Qv
  B := Kout hK X Qv (strip M Qv)
  B_le a ha := hM a fun v => by
    classical
    by_cases hv : v.1 ∈ Qv
    · rw [mem_Kout_of_mem ha hv]; exact inK_one _ _
    · have := mem_Kout_of_not_mem ha hv
      rwa [Setup.InKl, expo_strip, ite_eq_right hv] at this
  B_norm _ hk _ hb := conj_mem_Kout hk hb
  B_comm v _ _ hb := commute_incl _ (mem_Kout_of_mem (v := ⟨v.1, (t v).out⟩) hb v.2)
  M := KM hK X M
  M_le a ha := hM a ha
  M_norm _ hk _ hb := conj_mem_Kf hk hb
  lev := levAt M hQ
  mem n := {a | ∀ v : Z.Out, Z.InKl v.1 (levAt M hQ n) (X.comp v a)}
  split n a ha v := (t v).split_levAt (hQ := hQ) (n := n) (a := a) ha
  size := nm
  A := nm (strip M Qv) * ((∏ v ∈ Qv, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ base M Qv
  β := ((∏ v ∈ Qv, Ideal.absNorm v.asIdeal : ℕ) : ℝ)
  one_le := one_le_prod_nm Qv
  size_le n := by
    change ((Ideal.absNorm ((strip M Qv).1 * ppow Qv fun _ => base M Qv + n) : ℕ) : ℝ) ≤ _
    rw [map_mul, absNorm_ppow, nm, Nat.cast_mul, Nat.cast_pow, pow_add, mul_assoc]

/-- A window of scale `R` for the completion. -/
structure CWin (hK : KApi Z) (t : ∀ v : Qv, Pt hK X hc l v.1) (mfix : Z.Lev) (wd : ℝ → ℕ)
    (C₁ R : ℝ) where
  lev : Z.Lev
  lev_le : nm lev ≤ R ^ C₁
  dvd_lev : mfix.1 * ppow Qv (fun _ => 1) ∣ lev.1
  Y : Set (X.C → ZMod l)
  char : ∀ y ∈ Y, IsChar y
  ext : ∀ y ∈ Y, (extOf X hc).Extends (Kout hK X Qv mfix) y
  fixes : ∀ y ∈ Y, ∀ e : X.E, (∀ v : Z.Out, Z.InKl v.1 lev (X.comp v (X.θ e))) →
    (extOf X hc).Fixes e y
  rank : ∀ (e : X.E) (v : Qv), X.θ e ∈ K0 hK X →
    (locOf (Kv v.1) (t v).h2).Shallow ((t v).P.e (X.comp ⟨v.1, (t v).out⟩ (X.θ e))) →
    ∃ y : Fin (wd R) → X.C → ZMod l, (∀ j, y j ∈ Y) ∧
      Function.Surjective fun (c : X.C) j => y j ((extOf X hc).cj e c) - y j c

/-- **The combined window for the completion.** -/
theorem exists_cwins (t : ∀ v : Qv, Pt hK X hc l v.1) (wd : ℝ → ℕ) {R₁ : ℝ}
    (hw : ∀ R : ℝ, R₁ ≤ R → (wd R : ℝ) ≤ R) :
    ∃ (mfix : Z.Lev) (C₁ R₀ : ℝ), (∀ v ∈ Qv, ¬ mfix.1 ≤ v.asIdeal) ∧ 1 ≤ C₁ ∧
      ∀ R : ℝ, R₀ ≤ R → Nonempty (CWin hK t mfix wd C₁ R) := by
  classical
  have hQ : ∀ v ∈ Qv, v ∉ Z.S := fun v hv => (t ⟨v, hv⟩).out
  have hlev : ∀ U : Subgroup X.A,
      (∃ O : Subgroup X.E, IsOpen (O : Set X.E) ∧ O.map X.θ = U) →
      ∃ M : Z.Lev, ∀ a : X.A, (∀ v : Z.Out, Z.InKl v.1 M (X.comp v a)) → a ∈ U := by
    rintro _ ⟨O, hO, rfl⟩; exact exists_lev_of_open hO
  obtain ⟨U, D, C₁, R₀, ⟨h, rfl⟩, hC, hW⟩ := exists_windows (X := extOf X hc) (Kc := K0 hK X)
    X.compact (fun v => (t v).site) wd hw fun U h =>
      levels t hQ (hlev U h).choose (hlev U h).choose_spec
  refine ⟨strip (hlev U h).choose Qv, C₁, R₀, fun v hv hle => ?_, hC, fun R hR => ?_⟩
  · have := (expo_ne_zero_iff v (strip (hlev U h).choose Qv).2.1).2 hle
    rw [expo_strip, ite_eq_left hv] at this
    exact this rfl
  · obtain ⟨W⟩ := hW R hR
    exact ⟨⟨_, W.le, dvd_levAt _ hQ W.pos, W.Y, W.char, W.ext, W.fixes,
      fun e v he hs => W.rank e v ((t v).shallow he hs)⟩⟩

end

end QuaternionKernel.Abelian
