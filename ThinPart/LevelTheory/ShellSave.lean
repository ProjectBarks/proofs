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

public import ThinPart.LevelTheory.ShellLvl

@[expose] public section

set_option linter.all false

/-!
# The saving on the level from an abstract cover
-/

set_option autoImplicit false
set_option linter.all false

namespace LevelTheory.Sh

open Matrix Finset Real NumberField Place ThinPart Shared Loc
open LieArith (regTest)
open GapTheory.Lat (lieLat isLattice_lieLat br_mem_lieLat stab_lieLat)
open OrbitGeom (EFam RichFam famSet displ OrbLe SepLe exists_richFam richLen)
open scoped Classical commutatorElement

noncomputable section

variable {A : Amb} {P : Arith A} {r : Rat P} {e p₀ : ℕ} {E : ℝ}

/-- Approximation at `v` for powers of elements of `dl r`. -/
def Appr (r : Rat P) (e : ℕ) (v : Plc P.k) : Prop :=
  ∀ (T : Finset (Plc P.k)) (n : ℕ), v ∉ T → ∀ Y : Subgroup (Mat P.D P.k)ˣ,
    (∀ g ∈ dl r, r.DeepOff (lieLat r) T n g → g ^ e ∈ Y) →
    ∀ u, UnipAt (lieLat r) v P.ck u → ∃ y ∈ Y, AgreeAt (lieLat r) v 1 (y : Mat P.D P.k) u

theorem exists_appr (h : ApproxC A) (he : 0 < e) : ∃ p₁ : ℕ, ∀ (P : Arith A) (r : Rat P)
    (v : Plc P.k), p₁ < chr v → (chr v : 𝓞 P.k) ∉ v.asIdeal ^ 2 →
    SelfDualAt (lieLat r) v P.ck → r.EndAt (lieLat r) v → Appr r e v := by
  obtain ⟨e₁, he₁, h₁⟩ := GapTheory.exists_pow_mem_rlz A
  obtain ⟨p₁, h₂⟩ := h (e₁ * e) (Nat.mul_pos he₁ he)
  refine ⟨p₁, fun P r v hp hr hd hE T n hv Y hY u hu => ?_⟩
  obtain ⟨y, hy, -, ey⟩ := h₂ P r _ v (isLattice_lieLat r) (fun _ hy _ hz => br_mem_lieLat hy hz) hp hr hd hE
    T n hv Y (fun g hg => by
      rw [pow_mul]
      exact hY _ ⟨pow_mem (show g ∈ LieArith.normK r from ⟨hg.1, hg.2.1⟩) e₁, h₁ P g hg.1⟩
        ((mem_deepG (Y := base _ (isLattice_lieLat r))).1
          (pow_mem (mem_deepG.2 hg) e₁))) u hu
  exact ⟨y, hy, ey⟩

/-- The parameters of the top layers. -/
abbrev par (n e : ℕ) : TopPar := charPar (n * n) e (4 ^ (n * n) * n.factorial) 4

/-- The cost per unit of `logq` of an exempt prime. -/
abbrev cst (n e : ℕ) : ℝ := ((2 * (n * n + e) : ℕ) : ℝ)

namespace Shell

variable (C : Shell r e p₀ E)

/-- The elements deep off `v`. -/
def offG (v : Plc P.k) : Subgroup C.X := ⨅ w ∈ C.F.S.erase v, C.F.dp w

theorem mem_offG {v : Plc P.k} {x : C.X} :
    x ∈ C.offG v ↔ ∀ w ∈ C.F.S, w ≠ v → x ∈ C.F.dp w := by
  simp only [offG, Subgroup.mem_iInf, mem_erase, and_imp]
  exact forall_congr' fun w => ⟨fun h a b => h b a, fun h a b => h b a⟩

theorem fills_offG {v : Plc P.k} (hv : v ∈ C.F.S) (hg : Good C.a p₀ v) (hA : Appr r e v) :
    Fills (lieLat r) C.rep P.ck v (C.offG v) := fun u hu => by
  obtain ⟨T, n, hT, hl⟩ := C.lift v hv hg
  obtain ⟨_, ⟨x, hx, rfl⟩, ex⟩ := hA T n hT ((C.offG v).map C.rep) (fun g h1 h2 =>
    let ⟨x, hx, ex⟩ := hl g h1 h2; ⟨x, C.mem_offG.2 hx, ex⟩) u hu
  exact ⟨x, hx, ex⟩

theorem dm (v : Plc P.k) (x : C.X) : Dp C.lat v 0 (C.rep x : Mat P.D P.k) :=
  dp_of_stab (fun _ => stab_lieLat (C.mem x).1) v

/-- The reduction of `X`. -/
def rd (v : Plc P.k) : C.X →* (Mat P.D (Res (ofPrime v)))ˣ :=
  redH (P := P) (H := C.X) (base _ (isLattice_lieLat r)) v ((Units.coeHom (Mat P.D P.k)).comp C.rep) (C.dm v)

theorem site {v : Plc P.k} (hg : Good C.a p₀ v) : Site C.lat P.ck v :=
  ⟨P.simple.2.1, (isLattice_lieLat r).1, (isLattice_lieLat r).2, fun _ hy _ hz => br_mem_lieLat hy hz,
    fun g => (C.mem g).1.1, (C.off v hg.1).1⟩

/-- Every unipotent is reached inside `Z` by an element deep off `v`. -/
theorem exists_offG {v : Plc P.k} (hv : v ∈ C.F.S) (hg : Good C.a p₀ v) (hA : Appr r e v)
    (hF : Site.GoodF P.D (Res (ofPrime v)) (chr v)) (he : 0 < e) (hep : e < chr v)
    {u : Mat P.D (Res (ofPrime v))} (hu : Unip (Site.cr C.lat P.ck v) u) :
    ∃ x : C.Z, (x : C.X) ∈ C.offG v ∧ Site.ρ C.lat v (Site.φ C.lat v x) = u := by
  obtain ⟨hD, h8, hroot, -⟩ := hF P.simple.1
  obtain ⟨x, hx, y, hy, ex⟩ := exists_comm_pow h8 he hep (hroot _ (C.site hg).semi) (C.rd v)
    (C.offG v) (fun u hu => by
      obtain ⟨M, hM, rfl⟩ := exists_rm u
      obtain ⟨M, rfl⟩ := (cjm (C.lat.B v)).surjective M
      obtain ⟨x, hx, ex⟩ := C.fills_offG hv hg hA M (((C.site hg).unip_iff hD.le).2 ⟨hM, hu⟩)
      exact ⟨x, hx, (Site.red_eq (C.dm v x) hM).2 ex⟩) hu
  exact ⟨⟨_, C.comm_mem_Z x y⟩, Subgroup.pow_mem _ (mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx))
    (inv_mem hy)) e, ex⟩

theorem absorb_Z {v : Plc P.k} (hv : v ∈ C.F.S) (hg : Good C.a p₀ v) (hD : P.D ≤ chr v)
    (H : Subgroup C.Z) (hH : ∀ u, Unip (Site.cr C.lat P.ck v) u →
      ∃ x ∈ H, Site.ρ C.lat v (Site.φ C.lat v x) = u) (w : C.Z) :
    ∃ y ∈ H, y⁻¹ * w ∈ C.sys.sh v := by
  have := C.F.normal v hv (C.F.s v)
  have h := C.absorb v hv hg (H.map C.Z.subtype) (fun u hu => by
    obtain ⟨h1, h2⟩ := ((C.site hg).unip_iff hD).1 hu
    obtain ⟨x, hx, ex⟩ := hH _ h2
    exact ⟨x, ⟨x, hx, rfl⟩, (Site.red_eq (Site.int' x) h1).1 ex⟩) w.2.1
  obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, eyz⟩ := Subgroup.mem_sup_of_normal_right.1 h
  refine ⟨y, hy, C.mem_cut.2 fun _ => ?_⟩
  change (y : C.X)⁻¹ * w ∈ C.F.sh v
  rw [← eyz]; simpa using hz

/-- The top-layer bound at one good prime. -/
theorem top_at {v : Plc P.k} (hv : v ∈ C.F.S) (hg : Good C.a p₀ v) (hA : Appr r e v)
    (hF : Site.GoodF P.D (Res (ofPrime v)) (chr v)) (he : 0 < e) (hep : e < chr v)
    {ι : Type} [Fintype ι] (t : ι → C.Z) (i : ι)
    (ht : ¬ (ofPrime v).Ds 1 (regTest P.ck (nrP P) (C.lat.ρ (t i))))
    (l : List (Plc P.k)) (hl : v ∉ l) (H : Subgroup C.Z)
    (hS : Stable (gen t) H) (hN : C.sys.W l ⊓ C.sys.sh v ≤ H) (hH : H ≤ C.sys.W l) :
    TopB (C.sys.W l) H (gen t) (1 - (par A.n e).α) (par A.n e).κ ((par A.n e).β * logq v) := by
  have h0 := C.sys.index_sh hv
  have hn := GapTheory.dim_le_n P
  obtain ⟨hp, h8, hroot, hwall⟩ := hF P.simple.1
  have S := C.site hg
  let φ := Site.φ C.lat v
  have hW : ∀ u, Unip (Site.cr C.lat P.ck v) u → ∃ x ∈ C.sys.W l, Site.ρ C.lat v (φ x) = u :=
    fun u hu => let ⟨x, hx, ex⟩ := C.exists_offG hv hg hA hF he hep hu
      ⟨x, mem_meet.2 fun w hw => C.mem_cut.2 fun hwS =>
        C.mem_offG.1 hx w hwS fun e => hl (e ▸ hw), ex⟩
  have hsurj : ∀ u, Unip (Site.cr C.lat P.ck v) u → ∃ g, Site.ρ C.lat v g = u := fun u hu =>
    let ⟨_, _, ex⟩ := hW u hu; ⟨_, ex⟩
  have hgen : ∀ K : Subgroup (Site.Grp C.lat v),
      (∀ g, Unip (Site.cr C.lat P.ck v) (Site.ρ C.lat v g) → g ∈ K) → K = ⊤ := fun K hK => by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨w, rfl⟩ : ∃ w, φ w = g := MonoidHom.rangeRestrict_surjective _ g
    obtain ⟨y, hy, hyw⟩ := C.absorb_Z hv hg hp.le (K.comap φ) (fun u hu =>
      let ⟨x, _, ex⟩ := hW u hu; ⟨x, hK _ (ex ▸ hu), ex⟩) w
    have : φ (y⁻¹ * w) = 1 := MonoidHom.mem_ker.1
      ((Site.ker_φ (Y := C.lat) (v := v)).ge (C.sys.sh_le v hv hyw))
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    change φ w ∈ K
    rw [← this]; exact hy
  have ht' := regTest_rb (Ad.isSemisimple_rebase S.hc _) S.cint S.det_ne (nrP P) (Site.int' (t i))
    (by rwa [Site.cm, regTest_reb S.hc])
  have hB := charB_of _ Site.ρ_inj S.aut' hsurj hgen (hroot _ S.semi) (γ := φ (t i))
    (hwall _ ⟨nrP P, Nat.lt_succ_of_le (nrP_le P)⟩ S.semi
      (noMore_rb S.cint (NoMore.reb _ (noMoreP_nrP P))) _
      ⟨S.aut' (φ (t i)), (Group.isUnit _).map _⟩ ht')
  rw [card_res, ofPrime_q] at hB
  have hker : φ.ker = C.lat.congAt v 1 := Site.ker_φ
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hq
  have hq8 : (8 : ℝ) ≤ q := by
    rw [hq]; exact_mod_cast h8.le.trans (chr_le v)
  have hlq : logq v = log q := rfl
  have hq0 : 0 < q := by linarith
  refine topB_of_charB (φ := φ) (γ := t i)
    (Subgroup.subset_closure (Set.mem_range_self i)) hS (by positivity) (by norm_num) (logq_nonneg v)
    ?_ ?_ ?_ ⟨fun j => (hB.1 j).trans (by gcongr; norm_num), hB.2⟩ ?_ hN hH ?_ ?_ fun h w hw => ?_
  · have : log q ≤ log (((q - 1) / 2) ^ 2) := log_le_log hq0 (by nlinarith)
    rw [log_pow] at this
    rw [hlq, ← le_log_iff_exp_le (by linarith)]
    push_cast at this; linarith
  · rw [hlq, exp_log hq0]; linarith
  · have h1 : (H.map φ).index ≤ Ideal.absNorm v.asIdeal ^ (A.n * A.n) := by
      refine (Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)).trans ?_
      rw [Nat.card_eq_fintype_card]
      exact Site.card_grp_le.trans (Nat.pow_le_pow_right (lt_of_lt_of_le two_pos (two_le_absNorm v))
        (Nat.mul_le_mul hn hn))
    rw [hlq, ← log_pow]
    refine log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)) ?_
    rw [hq]; exact_mod_cast h1
  · exact hgen _ fun g hg => by
      obtain ⟨x, hx, ex⟩ := hW _ hg
      exact ⟨x, hx, Site.ρ_inj ex⟩
  · exact fun h => h0 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_index_of_le
      (hker ▸ C.sys.sh_le v hv)))
  · rw [hker]; exact (C.relIndex_sys_le hv).trans (C.good_le v hv hg)
  · obtain ⟨y, hy, hyw⟩ := C.absorb_Z hv hg hp.le H (fun u hu => by
      obtain ⟨g, eg⟩ := hsurj u hu
      obtain ⟨x, hx, ex⟩ := (h ▸ Subgroup.mem_top _ : g ∈ H.map φ)
      exact ⟨x, hx, ex ▸ eg⟩) w
    have := mul_mem hy (hN ⟨(Subgroup.mul_mem_cancel_left _ (inv_mem (hH hy))).2 hw, hyw⟩)
    rwa [mul_inv_cancel_left] at this

/-! ### Costs -/

theorem triv_le {v : Plc P.k} (hv : v ∈ C.F.S) :
    C.sys.triv v ≤ cst A.n e * logq v + if ¬ Good C.a p₀ v then log (C.F.idx v) else 0 := by
  have h1 : log ((C.sys.sh v).relIndex (C.lat.congAt v 1)) ≤ log (C.F.idx v) :=
    log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero (relIndex_ne_zero_of_le (C := ⊤)
      (by simpa using C.sys.index_sh hv) le_top))) (Nat.cast_le.2 (C.relIndex_sys_le hv))
  have h2 : (1 / 2 : ℝ) ≤ logq v := by
    have := log_two_gt_d9
    have := log_le_log two_pos (Nat.cast_le (α := ℝ).2 (two_le_absNorm v))
    unfold logq; push_cast at this; linarith
  have h3 : ((P.D * P.D : ℕ) : ℝ) ≤ (A.n * A.n : ℕ) :=
    Nat.cast_le.2 (Nat.mul_le_mul (GapTheory.dim_le_n P) (GapTheory.dim_le_n P))
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (A.n * A.n)) (logq_nonneg v)
  have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) e)
  have h6 := mul_le_mul_of_nonneg_right h3 (logq_nonneg v)
  rw [LvlSys.triv, cst]
  push_cast at *
  by_cases hg : Good C.a p₀ v
  · have : log (C.F.idx v) ≤ e :=
      (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (C.good_le v hv hg))
    rw [ite_eq_right (not_not.2 hg)]; linarith
  · rw [ite_eq_left hg]; linarith

theorem exempt_le (p₁ : ℕ) {b : 𝓞 P.k} (hb : b ≠ 0) :
    C.sys.exempt (fun v => Good C.a p₀ v ∧ p₁ < chr v ∧ b ∉ v.asIdeal) ≤
      cst A.n e * (P.deg * log p₀.factorial + E + log P.dsc +
        (P.deg * log p₁.factorial + logN b)) + E := by
  have h1 : ∑ v ∈ C.F.S.filter (¬ Good C.a p₀ ·), logq v ≤
      P.deg * log p₀.factorial + logN C.a + log P.dsc := sum_bad_le p₀ C.a_ne C.F.S
  have h2 : ∑ v ∈ C.F.S.filter (fun v => ¬ (p₁ < chr v ∧ b ∉ v.asIdeal)), logq v ≤
      P.deg * log p₁.factorial + logN b := sum_excl_le p₁ hb _ fun _ h => h
  have h3 : C.sys.exempt (fun v => Good C.a p₀ v ∧ p₁ < chr v ∧ b ∉ v.asIdeal) ≤
      cst A.n e * (∑ v ∈ C.F.S.filter (¬ Good C.a p₀ ·), logq v +
        ∑ v ∈ C.F.S.filter (fun v => ¬ (p₁ < chr v ∧ b ∉ v.asIdeal)), logq v) +
      ∑ v ∈ C.F.S.filter (¬ Good C.a p₀ ·), log (C.F.idx v) := by
    simp only [LvlSys.exempt, sum_filter, show C.sys.S = C.F.S from rfl]
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have := C.triv_le hv
    have h0 : 0 ≤ cst A.n e * logq v := mul_nonneg (Nat.cast_nonneg _) (logq_nonneg v)
    have := log_natCast_nonneg (C.F.idx v)
    by_cases g1 : Good C.a p₀ v <;> by_cases g2 : p₁ < chr v ∧ b ∉ v.asIdeal <;>
      simp only [g1, g2, not_true, not_false_eq_true, true_and, false_and, ite_true,
        ite_false] at * <;> linarith
  have := mul_le_mul_of_nonneg_left (show _ ≤ P.deg * log p₀.factorial + E + log P.dsc +
    (P.deg * log p₁.factorial + logN b) from add_le_add (h1.trans (by linarith [C.a_le])) h2)
    (Nat.cast_nonneg (α := ℝ) (2 * (A.n * A.n + e)))
  unfold cst at h3 ⊢; linarith [C.bad_le]

/-- The bound for one family. -/
theorem sepLe_shell {M N : ℕ} {B₀ : ℝ}
    (hB₀ : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (G : Type) [Group G]
      (Y : LatRep K n G) (Z : LvlSys Y) (ι : Type) [Fintype ι] (t : ι → G) (a : 𝓞 K), a ≠ 0 →
      (a : K) = lapDet Y.ρ t → ∀ good : Prime' K → Prop, Z.Top t (par A.n e) good →
      ∀ H : Subgroup G, (∀ g, (∀ v ∈ Z.S, g ∈ Z.dp v) → g ∈ H) → (∀ i, t i ∈ H) →
      FixB ⊤ H (gen t) (B₀ * Module.finrank ℚ K + 2 * (n * n : ℕ) * logN a +
        Z.exempt good + (1 - (par A.n e).α / 2) * log H.index))
    {t : EFam P.D N P.Γ} (ht : RichFam P.ck r.σ t) {u : Fin M → P.Γ}
    (hu : ∀ i, ∃ j, t j = u i) {R : ℝ} (hR : 0 ≤ R) {x : A.G} (hx : x ∈ famSet t R)
    (hidx : r.idx ≠ 0) (h0 : lapDet r.σ (fun i => u i ^ e) ≠ 0)
    {good : Plc P.k → Prop} {F : ℝ} (hF : C.sys.exempt good ≤ F)
    (htop : C.sys.Top (fun i => C.wit (u i)) (par A.n e) good) :
    SepLe (OrbitGeom.fixIn C.pr.range e t) (P.Γ ⊓ C.pr.range)
      (exp (B₀ * P.deg + 2 * (A.n * A.n : ℕ) * (htC A.n M e * (R + P.deg)) + F +
        (1 - (par A.n e).α / 2) * log r.idx)) := by
  obtain ⟨a, ha'⟩ := C.lat.exists_int_lapDet fun i => C.wit (u i)
  have ha'' := ha'.trans (C.lapDet_wit u)
  have ha : a ≠ 0 := fun h => h0 (by rw [← ha'', h]; simp)
  have hfix := hB₀ _ _ _ _ C.sys _ _ a ha ha' _ htop C.pre C.mem_pre_of_dp
    fun i => C.wit_mem _
  refine C.sepLe hu (hfix.mono ?_)
  have hux : ∀ i, displ (u i : A.G) x ≤ R := fun i => by
    obtain ⟨j, hj⟩ := hu i; exact hj ▸ hx j
  have h1 := logN_lapDet_rat_le r e hR (b := fun i => t (.inl i)) (fun i => hx _) hux ht.1 ha ha''
  rw [Fintype.card_fin] at h1
  have hD : ((P.D * P.D : ℕ) : ℝ) ≤ (A.n * A.n : ℕ) :=
    Nat.cast_le.2 (Nat.mul_le_mul (GapTheory.dim_le_n P) (GapTheory.dim_le_n P))
  have h2 : 2 * ((P.D * P.D : ℕ) : ℝ) * logN a ≤
      2 * (A.n * A.n : ℕ) * (htC A.n M e * (R + P.deg)) :=
    mul_le_mul (by linarith) h1 (log_natCast_nonneg _) (by positivity)
  obtain ⟨hi0, hi⟩ := C.index_pre_le hidx
  have h6 := mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hi0))
    (Nat.cast_le.2 hi)) (show 0 ≤ 1 - (par A.n e).α / 2 by linarith [(par A.n e).α_le])
  have : B₀ * (Module.finrank ℚ P.k : ℝ) = B₀ * P.deg := rfl
  linarith

/-- The top-layer input for one cover. -/
theorem top (Q : DimC P.D) (he : 0 < e) {p₁ : ℕ} (hep : e ≤ p₁) (hQ : Q.p₀ ≤ p₁)
    (hap : ∀ v, p₁ < chr v → (chr v : 𝓞 P.k) ∉ v.asIdeal ^ 2 →
      SelfDualAt (lieLat r) v P.ck → r.EndAt (lieLat r) v → Appr r e v)
    {u : Fin (A.n + 1) → P.Γ} (ht : regTest P.ck (nrP P) (r.σ (u 0 ^ e)) ≠ 0) {R : ℝ}
    (hR : 0 ≤ R) {x : A.G} (hx : displ (u 0 : A.G) x ≤ R) :
    ∃ good : Plc P.k → Prop, C.sys.exempt good ≤
      cst A.n e * ((Q.cost A.n e + log p₀.factorial + log p₁.factorial) * (R + P.deg) + E +
        log P.dsc) + E ∧ C.sys.Top (fun i => C.wit (u i)) (par A.n e) good := by
  have hrep : C.lat.ρ (C.wit (u 0)) = r.σ (u 0 ^ e) := C.rep_eq (C.rep_wit _)
  have hi : IsIntegral ℤ (r.σ (u 0 ^ e)) := hrep ▸ isIntegral_trans _
    (LieArith.isIntegral_of_preserves (isLattice_lieLat r).1 (isLattice_lieLat r).2
      (C.lat.stab _))
  obtain ⟨b, hb, hb', hlogb⟩ := Q.exists_int r hR hx ht hi
  refine ⟨_, (C.exempt_le p₁ hb).trans ?_, fun v hv hg l hl H hS hN hH => ?_⟩
  · refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl
    have := mul_nonneg (log_natCast_nonneg p₀.factorial) hR
    have := mul_nonneg (log_natCast_nonneg p₁.factorial) hR
    have := mul_nonneg (log_natCast_nonneg Q.p₀.factorial) (show 0 ≤ R + P.deg by
      linarith [P.one_le_deg])
    unfold DimC.cost; linarith
  · obtain ⟨hg, hp, hbv⟩ := hg
    refine C.top_at hv hg (hap v hp hg.2.2 (C.off v hg.1).1 (C.off v hg.1).2)
      (Q.good _ _ (hQ.trans_lt hp)) he (hep.trans_lt hp) _ 0 (fun h => ?_) l hl H hS hN hH
    refine not_ds_of_notMem hbv ?_
    rw [hb', sTest_eq]
    rw [hrep] at h
    have hN0 : (ofPrime v).Ds 0 ((Q.N : P.k) ^ hdeg (nrP P + 1)) :=
      ds_zero_iff.2 (_root_.pow_mem (natCast_mem _ _) _)
    exact (hN0.mul h).mono (by omega)

end Shell

/-- **Saving from an abstract cover.** -/
theorem save_of_shell (A : Amb) (hA : ApproxC A) (h : ShellC A) : SaveC A := by
  obtain ⟨T, e, p₀, C₀, B₀, he, hC₀, hB₀, hcore⟩ := h
  obtain ⟨p₂, hap⟩ := exists_appr hA he
  let Q : ∀ d : Fin (A.n + 1), DimC d := fun d => (nonempty_dimC d).some
  let p₁ : ℕ := max (max p₂ e) (univ.sup fun d => (Q d).p₀)
  let U := witProbe A he
  obtain ⟨B₂, hB₂, hlev⟩ := LvlSys.exists_level_le (par A.n e)
  set K : ℝ := ∑ d, (Q d).cost A.n e + log p₀.factorial + log p₁.factorial with hKdef
  have hK : 0 ≤ K := add_nonneg (add_nonneg (sum_nonneg fun d _ => (Q d).cost_nonneg A.n e)
    (log_natCast_nonneg _)) (log_natCast_nonneg _)
  set L : ℝ := T.len + U.len + richLen A.n with hL
  have hT := T.len_nonneg
  have hU0 := U.len_nonneg
  have hr0 : (0 : ℝ) ≤ richLen A.n := Nat.cast_nonneg _
  set c₁ : ℝ := 2 * (A.n * A.n : ℕ) * htC A.n U.M e
  set c₃ : ℝ := cst A.n e
  have hc₁ : 0 ≤ c₁ := mul_nonneg (by positivity) (htC_nonneg _ _ _)
  have hc₃ : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  refine ⟨max 2 (max T.q U.q), T.M + U.M, L, B₂ + c₁ + 1 + (2 + c₃) * C₀ + c₃ * K,
    (2 + c₃) * B₀ + c₃, (par A.n e).α / 2, by positivity, by positivity, by positivity,
    half_pos (par A.n e).α_pos,
    fun P r => ⟨fun t => T.ok r (fstT t) ∧ U.ok r (sndT t), fun R hR x hx => ?_,
      fun R hR hidx => ?_⟩⟩
  · have hd := P.one_le_deg
    have hu : 0 ≤ R + P.deg := by linarith
    have hle : ∀ c, c ≤ L → c * (R + P.deg) ≤ L * (R + P.deg) := fun c hc =>
      mul_le_mul_of_nonneg_right hc hu
    obtain ⟨t, ht, -, htx⟩ := exists_richFam r (N := 0) (le_max_left _ _) hR
      (r.goodR_subset _ _ hx)
    obtain ⟨s, hs, hsx⟩ := T.avail r trivial R x hR
      (r.goodR_anti (le_max_of_le_right (le_max_left _ _)) R hx)
    obtain ⟨u, hu', hux⟩ := U.avail r trivial R x hR
      (r.goodR_anti (le_max_of_le_right (le_max_right _ _)) R hx)
    refine ⟨withT t s u, ⟨?_, ?_⟩, richFam_withT r ht s u, mem_famSet_withT ?_
      (famSet_mono (hle _ (by linarith)) hsx) (famSet_mono (hle _ (by linarith)) hux)⟩
    · rwa [show fstT (withT t s u) = s from funext fun i => by simp [fstT, withT]]
    · rwa [show sndT (withT t s u) = u from funext fun i => by simp [sndT, withT]]
    · refine famSet_mono (le_trans ?_ (hle (richLen A.n) (by linarith))) htx
      exact mul_le_mul (richLen_le P) (by linarith) hR hr0
  · have hd := P.one_le_deg
    have hδ : 0 < P.dsc := one_pos.trans_le P.one_le_dsc
    have hJ : (0 : ℝ) < r.idx := Nat.cast_pos.2 (Nat.pos_of_ne_zero hidx)
    set E := C₀ * (R + P.deg) + B₀ * log P.dsc
    set F := c₃ * (K * (R + P.deg) + E + log P.dsc) + E
    set Q' := B₂ * P.deg + 2 * (A.n * A.n : ℕ) * (htC A.n U.M e * (R + P.deg)) + F +
        (1 - (par A.n e).α / 2) * log r.idx
    refine OrbLe.mono (m := exp (1 + E) * exp Q') (fun H hH hsep hc => ?_) (fun _ h => h)
      le_rfl ?_
    · rcases H.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
      · simp only [card_empty, Nat.cast_zero]; positivity
      obtain ⟨h1, h2, x, hx⟩ := hH t ht
      obtain ⟨C⟩ := hcore P r _ R hR h1.1 ⟨x, fun i => hx _, _, t, h2, hx⟩
      refine OrbLe.of_subgroup C.pr.range e (exp_pos _).le (exp_pos _).le C.sepLe_idx
        (fun s _ i => ⟨_, C.pr_wit (s i)⟩) (fun s hs hrs ⟨y, hy⟩ => ?_) H hH hsep hc
      obtain ⟨h0, hs'⟩ := mul_ne_zero_iff.1 hs.2
      let d : Fin (A.n + 1) := ⟨P.D, Nat.lt_succ_of_le (GapTheory.dim_le_n P)⟩
      obtain ⟨good, hF, hg⟩ := C.top (Q d) he (p₁ := p₁)
        (le_max_of_le_left (le_max_right _ _))
        (le_max_of_le_right (le_sup (f := fun d => (Q d).p₀) (mem_univ d)))
        (fun v hv => hap P r v (lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) hv))
        hs' hR (hy _)
      refine C.sepLe_shell hlev hrs (fun i => ⟨_, rfl⟩) hR hy hidx h0 (hF.trans ?_) hg
      have : (Q d).cost A.n e ≤ ∑ d, (Q d).cost A.n e :=
        single_le_sum (f := fun d => (Q d).cost A.n e) (fun d _ => (Q d).cost_nonneg A.n e)
          (mem_univ d)
      simp only [F, K, c₃]
      exact add_le_add (mul_le_mul_of_nonneg_left (by gcongr) hc₃) le_rfl
    · rw [← exp_add, rpow_def_of_pos hδ, rpow_def_of_pos hJ, ← exp_add, ← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_nonneg hB₂ hR
      simp only [Q', E, F, c₁]; linarith

end

end LevelTheory.Sh

/-- **Saving from an abstract cover.** -/
theorem LevelTheory.save_of_shell (A : Shared.Amb) (hA : Shared.ApproxC A)
    (h : LevelTheory.Sh.ShellC A) : Shared.SaveC A := LevelTheory.Sh.save_of_shell A hA h
