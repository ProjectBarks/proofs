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

public import TernaryKernel.Abelian.Adel

/-!
# The abelian window at one place
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.AB

open TernaryKernel CoreLib Module Filter Topology

noncomputable section

variable {Z : Setup} {Cx : Ctx Z} {l : ℕ} [Fact l.Prime]

/-- The data of an abelian layer at one place. -/
structure ASite (S : Site Cx) (l : ℕ) [Fact l.Prime] where
  y : Ch Cx l
  b : ℕ
  seed : IsSeed (locR (ρA Cx l) S.inc) b y
  a : ℕ
  a_pos : 1 ≤ a
  n : Lev
  ha : ∀ g ∈ Cg S.v a, ρA Cx l (S.inc g) y = y
  hout : ∀ x ∈ Cx.Uo S.v n, ρA Cx l x y = y
  hext : y ∈ extSub (X := extOf Cx) l (Cx.Uo S.v n)
  hp : (S.v.prime : ZMod l) ≠ 0

theorem exists_smooth (S : Site Cx) (y : Ch Cx l) :
    ∃ a, ∀ g ∈ Cg S.v a, ρA Cx l (S.inc g) y = y := by
  obtain ⟨U, ⟨O, hO, rfl⟩, hfix, -⟩ := exists_open_ext (X := extOf Cx) fun _ : Unit => y
  obtain ⟨a, -, -, ha, -⟩ := S.exists_split ((Cx.isOpen_map hO).mem_nhds (one_mem _))
  exact ⟨a, fun g hg => hfix () _ (ha g hg)⟩

theorem exists_asite (S : Site Cx) (hp : (S.v.prime : ZMod l) ≠ 0)
    (hmov : ∃ g, ∃ y, ρA Cx l (S.inc g) y ≠ y) : Nonempty (ASite S l) := by
  obtain ⟨x, z, hx⟩ : ∃ x z, unT (locR (ρA Cx l) S.inc) x z ≠ z := by
    by_contra h
    push Not at h
    obtain ⟨g, y, hy⟩ := hmov
    have : ((locR (ρA Cx l) S.inc).ker) = ⊤ :=
      eq_top_of_un (x := (1, 0)) (by simp) (LinearMap.ext (h _))
    have hg : g ∈ (locR (ρA Cx l) S.inc).ker := this ▸ Subgroup.mem_top g
    exact hy (LinearMap.congr_fun hg y)
  obtain ⟨b, y, hy⟩ := exists_seed hp (exists_smooth S) hx
  obtain ⟨U, ⟨O, hO, rfl⟩, hfix, hext⟩ := exists_open_ext (X := extOf Cx) fun _ : Unit => y
  obtain ⟨a, n, -, ha, hn⟩ := S.exists_split ((Cx.isOpen_map hO).mem_nhds (one_mem _))
  exact ⟨⟨y, b, hy, a + 1, by omega, n, fun g hg => hfix () _ (ha g (Cg_anti (by omega) hg)),
    fun x hx => hfix () _ (hn hx), hext _ hn (), hp⟩⟩

/-- The numerical comparison. -/
theorem le_exp_mul {s B k p e : ℕ} (h : s * l ^ k ≤ B) (hk : p ^ (3 * e) ≤ 128 * k) :
    (s : ℝ) ≤ Real.exp (-(Real.log l / 128) * ((p : ℝ) ^ 3) ^ e) * B := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hlog : 0 < Real.log l := Real.log_pos hl
  have h' : (s : ℝ) * (l : ℝ) ^ k ≤ B := by exact_mod_cast h
  have hk' : ((p : ℝ) ^ 3) ^ e ≤ 128 * k := by rw [← pow_mul]; exact_mod_cast hk
  have hpos : (0 : ℝ) < (l : ℝ) ^ k := by positivity
  calc (s : ℝ) = (l : ℝ) ^ k * s / (l : ℝ) ^ k := by field_simp
    _ ≤ B / (l : ℝ) ^ k := by rw [mul_comm]; gcongr
    _ = Real.exp (-(k * Real.log l)) * B := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ _ := by
      gcongr
      nlinarith

namespace ASite

variable {S : Site Cx} (D : ASite S l)

/-- The translated seed. -/
def w (e : ℕ) : Ch Cx l := ρA Cx l (S.inc (bb S.v e)) D.y

/-- The span of its orbit. -/
abbrev Y (e : ℕ) : Submodule (ZMod l) (Ch Cx l) := orbitSpan (ρA Cx l) Cx.K1 (D.w e)

theorem fix_w (e : ℕ) {g : Cx.X.A} (hg : g ∈ S.Vk (D.a + 3 * e) D.n) :
    ρA Cx l g (D.w e) = D.w e := by
  rw [← S.inc_cmp_mul_out g, rep_mul, w]
  have hc : Commute (S.out g) (S.inc (bb S.v e)) := (S.commute _ _).symm
  rw [rep_comm _ hc, D.hout _ (out_mem_Uo' hg.2), ← rep_mul, ← map_mul,
    show S.cmp g * bb S.v e = bb S.v e * ((bb S.v e)⁻¹ * S.cmp g * bb S.v e) by group,
    map_mul, rep_mul, D.ha _ (conj_bb_inv_mem_Cg hg.1)]

theorem fix_Y {e : ℕ} {g : Cx.X.A} (hg : g ∈ S.Vk (D.a + 3 * e) D.n) {z : Ch Cx l}
    (hz : z ∈ D.Y e) : ρA Cx l g z = z :=
  fixed_of_mem_orbitSpan (fun k hk => by
    have h1 : k⁻¹ * g * k ∈ S.Vk (D.a + 3 * e) D.n := by
      simpa using S.conj_mem_Vk (inv_mem hk) hg
    rw [rep_swap _ (g' := k) (h' := k⁻¹ * g * k) (by group), D.fix_w e h1]) hz

theorem ext_Y {e : ℕ} {z : Ch Cx l} (hz : z ∈ D.Y e) :
    z ∈ extSub (X := extOf Cx) l (Cx.Uo S.v D.n) := by
  refine orbitSpan_le (fun k hk => ?_) hz
  rw [w, ← rep_mul]
  refine repA_mem_extSub (X := extOf Cx) (fun c hc => ?_) D.hext
  have e1 : (k * S.inc (bb S.v e))⁻¹ * c * (k * S.inc (bb S.v e)) = k⁻¹ * c * k := by
    have hc : k⁻¹ * c * k ∈ Cx.Uo S.v D.n := by simpa using Cx.conj_mem_Uo (inv_mem hk) hc
    rw [mul_inv_rev, show (S.inc (bb S.v e))⁻¹ * k⁻¹ * c * (k * S.inc (bb S.v e)) =
      (S.inc (bb S.v e))⁻¹ * (k⁻¹ * c * k * S.inc (bb S.v e)) by group,
      ← (S.commute' (Cx.mem_Uo.1 hc).2).eq, inv_mul_cancel_left]
  change (k * S.inc (bb S.v e))⁻¹ * c * (k * S.inc (bb S.v e)) ∈ Cx.Uo S.v D.n
  rw [e1]
  simpa using Cx.conj_mem_Uo (inv_mem hk) hc

theorem finite_Y {e : ℕ} {T : Finset Cx.Δ}
    (hT : ∀ g : Cx.Δ, ∃ c ∈ T, Cx.X.θ (c⁻¹ * g : Cx.Δ) ∈ S.Vk (D.a + 3 * e) D.n) :
    FiniteDimensional (ZMod l) (D.Y e) ∧ finrank (ZMod l) (D.Y e) ≤ T.card := by
  classical
  obtain ⟨h1, h2⟩ := finrank_orbitSpan_le (ρ := ρA Cx l) (K := Cx.K1) (w := D.w e)
    (T.image fun c : Cx.Δ => ρA Cx l (Cx.X.θ c) (D.w e)) fun k hk => by
      obtain ⟨c, hc, hc'⟩ := hT (Cx.lift ⟨k, hk⟩)
      refine Finset.mem_image.2 ⟨c, hc, ?_⟩
      have := D.fix_w e hc'
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Cx.θ_lift] at this
      conv_lhs => rw [← this]
      rw [← rep_mul, mul_inv_cancel_left]
  exact ⟨h1, h2.trans Finset.card_image_le⟩

theorem inc_Y {e : ℕ} {g : G3 S.v} (hg : g ∈ Cg S.v 0) {z : Ch Cx l} (hz : z ∈ D.Y e) :
    ρA Cx l (S.inc g) z ∈ D.Y e := orbitSpan_stable (S.inc_mem.2 hg) hz

theorem tw {e : ℕ} {g : Cx.X.A} (hg : g ∈ Cx.K1) {d : Tor S.v}
    (hd : S.cmp g = Tor.emb S.v d) : Tw (ρA Cx l) S.inc (D.Y e) g d where
  mem _ hz := orbitSpan_stable hg hz
  comm k hk := ext_site S (by rw [map_mul, map_mul, hd, S.cmp_inc, (hk d).eq])
    (by simp [S.out_inc])
  twist x := ext_site S (by rw [map_mul, map_mul, hd, S.cmp_inc, S.cmp_inc, d.emb_mul_un])
    (by simp [S.out_inc])

theorem tws {e : ℕ} {g : Cx.X.A} (hg : g ∈ Cx.K1) (hd : S.cmp g = sw) :
    TwS (ρA Cx l) S.inc (D.Y e) g where
  mem _ hz := orbitSpan_stable hg hz
  tor d := ext_site S (by rw [map_mul, map_mul, hd, S.cmp_inc, S.cmp_inc, sw_mul_emb])
    (by simp [S.out_inc])
  twist x := ext_site S (by rw [map_mul, map_mul, hd, S.cmp_inc, S.cmp_inc, sw_mul_un])
    (by simp [S.out_inc])

theorem acts_Y (e : ℕ) : Acts (base (ρA Cx l) S.inc (D.Y e) (3 * e + D.b + 1))
    (unT (locR (ρA Cx l) S.inc)) (3 * e + D.b + 1) :=
  acts_base fun _ hx _ hz => D.inc_Y (un_mem_Cg.2 hx) hz

theorem w_mem_base {e : ℕ} (he : D.a ≤ 3 * e) :
    D.w e ∈ base (ρA Cx l) S.inc (D.Y e) (3 * e + D.b + 1) := by
  refine mem_base.2 ⟨⟨self_mem_orbitSpan, (D.seed.bb e).fix⟩, fun d hd => ?_⟩
  rw [w, rep_comm _ ((d.commute_bb e).map S.inc), D.ha _ (Cg_anti (by omega) hd)]

theorem rank {e : ℕ} (he : D.a ≤ 3 * e) (hk : S.d.k0 < 3 * e + D.b + 1)
    [FiniteDimensional (ZMod l) (D.Y e)] {lv : ℕ} (hlv : lv ≤ 3 * e + D.b + 1)
    {x c y : Cx.X.A} (hxK : x ∈ Cx.K1) (hcK : c ∈ Cx.K1) (hyK : y ∈ Cx.K1)
    {τ σ : Tor S.v} (hP : GPair S.d.k0 lv τ σ)
    (hx : S.cmp x = Tor.emb S.v τ) (hy : S.cmp y = Tor.emb S.v σ) (hc : S.cmp c = sw)
    (ho : S.out x ∈ Cx.Uo S.v D.n) :
    S.v.prime ^ (3 * e + D.b + 1) ≤ 128 * qRank (aug (ρA Cx l) (Vin S 1) (D.Y e))
      (ρA Cx l x) (ρA Cx l y) (ρA Cx l c) := by
  have hB := D.acts_Y e
  have ha := D.a_pos
  refine le_qRank_aug D.hp (fun _ hx _ hz => D.inc_Y (un_mem_Cg.2 hx) hz)
    (fun d _ hz => D.inc_Y d.emb_mem hz)
    (aug_le_self fun h hh _ hz => orbitSpan_stable (Vin_le_Vk.trans (S.Vk_le 1 D.n) hh) hz)
    (zp_le_aug hB (by omega) fun _ => inc_mem_Vin)
    ((Submodule.ne_bot_iff _).2 ⟨_, (D.seed.bb e).mem_zp hB D.hp (D.w_mem_base he),
      (D.seed.bb e).ne⟩) hk hlv hP (D.tw hxK hx) (D.tw hyK hy) (D.tws hcK hc) fun z hz => ?_
  conv_lhs => rw [← S.inc_cmp_mul_out x]
  rw [rep_mul, D.fix_Y (Uo_le_Vk ho) hz, hx]

/-- The abelian windows at one place. -/
theorem windows
    (hn : ∀ w, w ≠ S.v → D.n.1.factorization w.prime ≤ S.d.mfix.factorization w.prime) :
    Windows S.v.prime Z.c S.d.Good := by
  obtain ⟨c₀, hc₀⟩ := S.exists_cover_Δ D.n
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  refine windows_of (prime_prime S.v).two_le c₀ D.a (D.a + S.d.k0 + 1) l
    (c := Real.log l / 128) (by have := Real.log_pos hl; positivity) fun e he => ?_
  obtain ⟨T, hT, hT'⟩ := hc₀ (D.a + 3 * e)
  obtain ⟨hfin, hcard⟩ := D.finite_Y hT'
  have ha := D.a_pos
  let Sp := spl S (D.a + 3 * e) (by omega) D.n
  obtain ⟨R, O, hRP, hO, hker, hfinR, hrank, hcat⟩ := Spl.exists_cq' (Δ := Cx.Δ) rfl
    (Sp.exists_cq (Y := D.Y e)
    (prime_prime S.v) D.hp (fun _ hk _ hz => orbitSpan_stable hk hz) (fun _ => D.ext_Y)
    fun _ hz _ hg => D.fix_Y hg hz)
  have : R.P.FiniteIndex := ⟨hRP ▸ AB.T.relIndex_ne_zero_of_isOpen Cx.isCompact_Δ
    (Sp.isOpen_pre Sp.isOpen_V)⟩
  have := R.finite_Q
  have hsurj : Function.Surjective R.pr := QuotientGroup.mk'_surjective _
  refine ⟨Site.win (W := Cx) R.pr hsurj hO hker R.B, Site.win_surj _ _ _ _ _,
    (S.card_quot_le R.pr hsurj R.B hT' fun g hg => R.pr_mem_B (hRP.ge hg)).trans hT, ?_, fun lv hlv => ?_⟩
  · rw [Site.win_ker]
    exact R.card_B_le.trans (Nat.pow_le_pow_right (Fact.out : l.Prime).pos
      (hrank.trans (hcard.trans hT)))
  · refine S.catches _ _ _ _ _ hn fun x cc y τ σ hP hxy hx hy hcc ho =>
      le_exp_mul (hcat x cc y _ hxy le_rfl)
      (le_trans ?_ (D.rank (by omega) (by omega) (lv := lv) (by omega) (cm x cc).2
        (inv_mem cc.2) y.2 hP hx hy (by rw [map_inv, hcc, sw_inv]) ho))
    exact Nat.pow_le_pow_right (prime_prime S.v).pos (by omega)

end ASite

end

end LayerLib.AB
