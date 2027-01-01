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

public import OddDegreeKernel.NonabelianLayers.Assemble
public import OddDegreeKernel.NonabelianLayers.Win
public import OddDegreeKernel.NonabelianLayers.Cycles2
import all OddDegreeKernel.NonabelianLayers.Assemble

/-! # The nonabelian window at one place -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs MulAut NL NL.Socle

namespace NL

variable {Z : Setup} {W : Ctx Z} {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]

/-- The data of a nonabelian layer at one place. -/
structure NSite (S : Site W) (L : Socle W.X.θ Φ) where
  hL : IsOpen (L.base.ker : Set W.X.C)
  hK : ∀ g ∈ Cg Z S.v 0, S.inc g ∈ L.stab
  hmov : ∃ g, S.inc g ∉ L.stab
  a : ℕ
  n : Lev
  hn : n.1 ∣ S.d.mfix
  ha : ∀ g ∈ Cg Z S.v a, S.inc g ∈ L.innerAt L.i₀
  hout : ∀ x ∈ W.Uo S.v n, x ∈ L.innerAt L.i₀
  hN : ¬ S.v.prime ∣ Nat.card (MulAut Φ)

namespace NSite

variable {S : Site W} {L : Socle W.X.θ Φ} (D : NSite S L)
include D

/-! ## The stabilizer -/

omit D in
theorem ext' {x y : W.X.A} (h1 : S.cmp x = S.cmp y) (h2 : S.out x = S.out y) : x = y := by
  rw [← S.inc_cmp_mul_out x, ← S.inc_cmp_mul_out y, h1, h2]

omit D in
theorem cmp_of_Uo {m : Lev} {c : W.X.A} (hc : c ∈ W.Uo S.v m) : S.cmp c = 1 := by
  change S.e _ = 1; rw [(W.mem_Uo.1 hc).2, map_one]

theorem proj_ne_top : L.stab.map S.cmp ≠ ⊤ := by
  intro h
  have : (L.stab.comap S.inc).Normal := ⟨fun g hg q => by
    obtain ⟨z, hz, rfl⟩ : q ∈ L.stab.map S.cmp := h ▸ Subgroup.mem_top q
    rw [Subgroup.mem_comap]
    have e : S.inc (S.cmp z * g * (S.cmp z)⁻¹) = z * S.inc g * z⁻¹ :=
      ext' (S := S) (by simp [S.cmp_inc]) (by simp [S.out_inc])
    rw [e]; exact mul_mem (mul_mem hz hg) (inv_mem hz)⟩
  have htop := eq_top_of_normal (N := L.stab.comap S.inc) D.hK
  obtain ⟨g, hg⟩ := D.hmov
  exact hg (show g ∈ L.stab.comap S.inc from htop ▸ Subgroup.mem_top g)

theorem dp_of_mem {c : W.X.A} (hc : S.cmp c = 1) {w : Vc Z S.v}
    (h : c * S.inc (un w) ∈ L.stab) : Dp2 0 w := by
  refine (un_mem_iff_of_ne_top (H := L.stab.map S.cmp)
    (fun g hg => ⟨_, D.hK g hg, S.cmp_inc g⟩) D.proj_ne_top w).1 ⟨_, h, ?_⟩
  rw [map_mul, hc, one_mul, S.cmp_inc]

/-! ## Points -/

omit D in
/-- The representative of a point. -/
def rep (e : ℕ) (c : W.X.A) (x : Vc Z S.v) : W.X.A := c * S.inc (un x * bb Z S.v e)

omit D in
/-- The point `c un(x) bb^e i₀`. -/
def pt (e : ℕ) (c : W.X.A) (x : Vc Z S.v) : L.Idx := rep e c x • L.i₀

omit D in
theorem cmp_rep (e : ℕ) {c : W.X.A} (hc : S.cmp c = 1) (x : Vc Z S.v) :
    S.cmp (rep e c x) = un x * bb Z S.v e := by rw [rep, map_mul, hc, one_mul, S.cmp_inc]

omit D in
theorem out_rep (e : ℕ) (c : W.X.A) (x : Vc Z S.v) : S.out (rep e c x) = S.out c := by
  rw [rep, map_mul, S.out_inc, mul_one]

theorem dp_of_pt_eq {e : ℕ} {c c' : W.X.A} (hc : c ∈ W.Uo S.v lev1) (hc' : c' ∈ W.Uo S.v lev1)
    {x y : Vc Z S.v} (h : pt (L := L) e c x = pt e c' y) : Dp2 (Z.n * e) (y - x) := by
  have : (rep e c x)⁻¹ * rep e c' y ∈ L.stab := by
    rw [← L.smul_i₀_eq_iff, mul_smul, inv_smul_eq_iff]; exact h.symm
  have e1 : (rep e c x)⁻¹ * rep e c' y =
      c⁻¹ * c' * S.inc (un ((pp S.v (Z.n * e))⁻¹ • (y - x))) := ext' (S := S)
    (by rw [← conj_un_bb]; simp [cmp_rep e (cmp_of_Uo hc), cmp_rep e (cmp_of_Uo hc'),
      cmp_of_Uo hc, cmp_of_Uo hc', S.cmp_inc])
    (by simp [out_rep, S.out_inc])
  rw [e1] at this
  exact (dp2_inv_smul_iff (n := 0)).1 (D.dp_of_mem (cmp_of_Uo (mul_mem (inv_mem hc) hc')) this)

theorem pt_eq {e : ℕ} (c : W.X.A) {x y : Vc Z S.v} (h : Dp2 (Z.n * e) (y - x)) :
    pt (L := L) e c x = pt e c y := by
  have : (rep e c x)⁻¹ * rep e c y ∈ L.stab := by
    rw [rep, rep, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, conj_un_bb]
    exact D.hK _ (un_mem_Cg.2 ((dp2_inv_smul_iff (n := 0)).2 h))
  rw [← L.smul_i₀_eq_iff, mul_smul, inv_smul_eq_iff] at this
  exact this.symm

theorem smul_pt (e : ℕ) {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1) {τ : Tor Z S.v}
    (hg : S.cmp g = Tor.emb S.v τ) (x : Xi (Ix Z) S.v.prime (Z.n * e)) :
    g • pt (L := L) e c (liftX x) = pt e (S.out g * c) (liftX (Tor.rr S.v _ τ * x)) := by
  have e1 : g * rep e c (liftX x) =
      rep e (S.out g * c) (sc τ.r (liftX x)) * S.inc (Tor.emb S.v τ) := ext' (S := S)
    (by rw [map_mul, map_mul, cmp_rep e (cmp_of_Uo hc), cmp_rep e (by simp [S.cmp_out,
      cmp_of_Uo hc]), hg, S.cmp_inc, tor_mul_un_bb])
    (by simp [out_rep, S.out_inc, S.out_out])
  have h0 := D.pt_eq (e := e) (S.out g * c) (x := sc τ.r (liftX x))
    (y := liftX (Tor.rr S.v (Z.n * e) τ * x)) (liftX_mul τ x).symm
  rw [← h0, pt, pt, ← mul_smul, e1, mul_smul,
    (L.smul_i₀_eq_iff _).2 (D.hK _ τ.emb_mem)]

theorem inner_conj {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1) (ho : S.out g ∈ W.Uo S.v D.n) :
    c⁻¹ * S.out g * c ∈ L.innerAt L.i₀ := D.hout _
    ⟨W.conj_mem_K' (W.mem_Uo.1 hc).1 (W.mem_Uo.1 ho).1,
      by simp [(W.mem_Uo.1 hc).2, W.comp_out]⟩

theorem smul_pt' (e : ℕ) {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1) {τ : Tor Z S.v}
    (hg : S.cmp g = Tor.emb S.v τ) (ho : S.out g ∈ W.Uo S.v D.n) (x : Xi (Ix Z) S.v.prime (Z.n * e)) :
    g • pt (L := L) e c (liftX x) = pt e c (liftX (Tor.rr S.v _ τ * x)) := by
  rw [D.smul_pt e hc hg, pt, pt]
  set z := liftX (Tor.rr S.v (Z.n * e) τ * x)
  have e1 : rep e (S.out g * c) z = rep e c z * (c⁻¹ * S.out g * c) := ext' (S := S)
    (by simp [rep, S.cmp_out, cmp_of_Uo hc]) (by simp [out_rep, S.out_out]; group)
  rw [e1, mul_smul, fix_of_innerAt (D.inner_conj hc ho)]

/-- Inner holonomy. -/
theorem inner_pt {e : ℕ} (he : D.a ≤ Z.n * e) {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1)
    {τ : Tor Z S.v} (hg : S.cmp g = Tor.emb S.v τ) (ho : S.out g ∈ W.Uo S.v D.n)
    (hτ : Tor.emb S.v τ ∈ Cg Z S.v (Z.n * e)) (x : Xi (Ix Z) S.v.prime (Z.n * e)) :
    g ∈ L.innerAt (pt e c (liftX x)) := by
  have h1 : Tor.rr S.v (Z.n * e) τ = 1 := by
    rw [Tor.rr_apply, (Tor.rd_eq_one_iff _ _).2 hτ]; exact map_one (Tor.ratioHom _ _)
  have h2 : Dp2 0 ((pp S.v (Z.n * e))⁻¹ • (sc τ.r (liftX x) - liftX x)) := by
    have := liftX_mul τ x
    rw [h1, one_mul] at this
    exact (dp2_inv_smul_iff (n := 0)).2 this
  obtain ⟨w, hw, hw'⟩ := un_eq_pow D.hN h2
  have h3 : S.inc (un ((pp S.v (Z.n * e))⁻¹ • (sc τ.r (liftX x) - liftX x))) ∈ L.innerAt L.i₀ := by
    rw [hw', map_pow]
    exact pow_mem_innerAt ((L.smul_i₀_eq_iff _).2 (D.hK _ (un_mem_Cg.2 hw)))
  have h5 := conj_mem_innerAt (rep e c (liftX x))
    (mul_mem (D.inner_conj hc ho) (mul_mem h3 (D.ha _ (Cg_anti he hτ))))
  have e1 : rep e c (liftX x) * (c⁻¹ * S.out g * c *
      (S.inc (un ((pp S.v (Z.n * e))⁻¹ • (sc τ.r (liftX x) - liftX x))) *
        S.inc (Tor.emb S.v τ))) * (rep e c (liftX x))⁻¹ = g := ext' (S := S)
    (by rw [← map_mul S.inc, ← conj_tor_bb]
        simp [cmp_rep e (cmp_of_Uo hc), S.cmp_out, cmp_of_Uo hc, S.cmp_inc, hg, mul_assoc])
    (by simp [out_rep, S.out_inc, S.out_out]; group)
  rwa [e1] at h5

/-! ## The window -/

omit D in
variable (S L) in
/-- The window `K bb^e i₀`. -/
def orb (e : ℕ) : SubMulAction W.K1 L.Idx where
  carrier := {i | ∃ k ∈ W.K1, k • S.inc (bb Z S.v e) • L.i₀ = i}
  smul_mem' k := by
    rintro _ ⟨k', hk', rfl⟩
    exact ⟨k * k', mul_mem k.2 hk', mul_smul _ _ _⟩

omit D in
theorem pt_mem_orb (e : ℕ) {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) (x : Xi (Ix Z) S.v.prime (Z.n * e)) :
    pt (L := L) e c (liftX x) ∈ orb S L e :=
  ⟨c * S.inc (un (liftX x)), mul_mem (W.mem_Uo.1 hc).1 (S.inc_mem.2 (un_mem_Cg.2 (liftX_mem x))),
    by rw [pt, rep, map_mul, mul_smul, mul_smul, mul_smul]⟩

theorem inner_orb {e : ℕ} {g : W.X.A} (hg : g ∈ S.Vk (D.a + Z.n * e) D.n) {i : L.Idx}
    (hi : i ∈ orb S L e) : g ∈ L.innerAt i := by
  obtain ⟨k, hk, rfl⟩ := hi
  have hg' : k⁻¹ * g * k ∈ S.Vk (D.a + Z.n * e) D.n := by
    simpa using S.conj_mem_Vk (inv_mem hk) hg
  have h1 : S.out (k⁻¹ * g * k) ∈ L.innerAt L.i₀ := D.hout _ ⟨hg'.2, W.comp_out _ _⟩
  have h2 := D.ha _ (conj_bb_inv_mem_Cg hg'.1)
  have h3 := conj_mem_innerAt (k * S.inc (bb Z S.v e)) (mul_mem h2 h1)
  have e1 : k * S.inc (bb Z S.v e) * (S.inc ((bb Z S.v e)⁻¹ * S.cmp (k⁻¹ * g * k) * bb Z S.v e) *
      S.out (k⁻¹ * g * k)) * (k * S.inc (bb Z S.v e))⁻¹ = g := ext' (S := S)
    (by simp [S.cmp_out, S.cmp_inc, mul_assoc]) (by simp [S.out_inc, S.out_out]; group)
  rwa [e1, mul_smul] at h3

/-- The family of factors. -/
def fam (_D : NSite S L) (e : ℕ)
 : Fam L W.Δ (orb S L e) where
  pt := Function.Embedding.subtype _
  perm := (MulAction.toPermHom W.K1 (orb S L e)).comp (W.X.θ.subgroupComap W.K1)
  equi _ _ := rfl
  le := W.C_le_Δ

theorem finite_orb {e : ℕ} {T : Finset W.Δ}
    (hT : ∀ g : W.Δ, ∃ c ∈ T, W.X.θ (c⁻¹ * g : W.Δ) ∈ S.Vk (D.a + Z.n * e) D.n) :
    Finite (orb S L e) ∧ Nat.card (orb S L e) ≤ T.card := by
  have hmem : ∀ k : W.X.A, k ∈ W.K1 → k • S.inc (bb Z S.v e) • L.i₀ ∈ orb S L e :=
    fun k hk => ⟨k, hk, rfl⟩
  let f : T → orb S L e := fun c => ⟨_, hmem _ c.1.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, k, hk, rfl⟩
    obtain ⟨c, hc, hc'⟩ := hT (W.lift ⟨k, hk⟩)
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    have := fix_of_innerAt (D.inner_orb hc' (hmem 1 (one_mem _)))
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, W.θ_lift, one_smul, mul_smul,
      inv_smul_eq_iff] at this
    exact this.symm
  exact ⟨Finite.of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans_eq
    (Nat.card_eq_finsetCard T)⟩

/-- The embedding of `Ξ`. -/
def emb (e : ℕ) {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) : Xi (Ix Z) S.v.prime (Z.n * e) ↪ orb S L e :=
  ⟨fun x => ⟨_, pt_mem_orb e hc x⟩, fun _ _ h =>
    ((liftX_eq_iff _ _).1 (D.dp_of_pt_eq hc hc (congrArg Subtype.val h))).symm⟩

theorem perm_emb {e : ℕ} {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) {g : W.Δ} {τ : Tor Z S.v}
    (hg : S.cmp (W.X.θ g) = Tor.emb S.v τ) (ho : S.out (W.X.θ g) ∈ W.Uo S.v D.n)
    (x : Xi (Ix Z) S.v.prime (Z.n * e)) :
    (D.fam e).perm g (D.emb e hc x) = D.emb e hc (Tor.rr S.v _ τ * x) :=
  Subtype.ext (D.smul_pt' e hc hg ho x)

theorem bound {e : ℕ} (he : D.a ≤ Z.n * e) (hk : S.d.k0 < Z.n * e) [Fintype (orb S L e)]
    [DecidableEq (orb S L e)] {x y : W.Δ} {τ σ : Tor Z S.v} (hP : GPair S.d.k0 τ σ)
    (hx : S.cmp (W.X.θ x) = Tor.emb S.v τ) (hy : S.cmp (W.X.θ y) = Tor.emb S.v σ)
    (ho : S.out (W.X.θ x) ∈ W.Uo S.v D.n) :
    (Nat.card (commSet (QuotientGroup.mk' (D.fam e).B)
      (QuotientGroup.mk' _ ((D.fam e).pr x)) (QuotientGroup.mk' _ ((D.fam e).pr y))) : ℝ) ≤
      rho Φ ^ ((Nat.card (Cycles (Tor.rr S.v (Z.n * e) τ)) : ℝ) / 3) * Nat.card (D.fam e).B := by
  rw [(D.fam e).card_B]
  have h1 : (1 : W.X.A) ∈ W.Uo S.v lev1 := one_mem _
  have h2 : S.out (W.X.θ y) ∈ W.Uo S.v lev1 := W.out_mem_Uo y.2
  have hin : ∀ {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) (z : Xi (Ix Z) S.v.prime (Z.n * e)),
      ∃ b, (D.fam e).mono.α ((D.fam e).pr x ^ orderOf (Tor.rr S.v (Z.n * e) τ)) (D.emb e hc z) =
        conj b := fun {c} hc z => by
    rw [← map_pow, hP.orderOf_rr hk]
    refine exists_aut_of_innerAt (g := ((x ^ S.v.prime ^ (Z.n * e - S.d.k0) : W.Δ) : W.X.E))
      (D.inner_pt he hc (τ := τ ^ S.v.prime ^ (Z.n * e - S.d.k0)) ?_ ?_ ?_ z)
    · rw [Subgroup.coe_pow, map_pow, map_pow, hx, map_pow]
    · rw [Subgroup.coe_pow, map_pow, map_pow]; exact pow_mem ho _
    · rw [map_pow]; exact hP.pow_mem hk
  refine (D.fam e).mono.card_commSet_le_of_emb₂ (D.fam e).range_mono (conj_inj L.nonabelian)
    _ _ (D.emb e h1) (D.emb e h2) (D.perm_emb h1 hx ho) (D.perm_emb h2 hx ho)
    (fun z => Subtype.ext ?_) (hP.not_mem hk)
    (fun z z' h => ((liftX_eq_iff _ _).1 (D.dp_of_pt_eq h1 h2 (congrArg Subtype.val h))).symm)
    fun z => ⟨hin h1 z, hin h2 z⟩
  have := D.smul_pt e h1 hy z
  rwa [mul_one] at this

/-- The nonabelian windows at one place. -/
theorem windows : Windows (S.d.Good S.v) := by
  classical
  obtain ⟨c₀, hc₀⟩ := S.exists_cover_Δ D.n
  have hr0 := rho_pos Φ
  have hr1 := rho_lt_one Φ
  have hlog : Real.log (rho Φ) < 0 := Real.log_neg hr0 hr1
  have hn5 := Z.five_le
  have hle : ∀ e, e ≤ Z.n * e := fun e => Nat.le_mul_of_pos_left e (by omega)
  refine windows_of (q := Z.n) (d := Z.n * Z.n) (prime_prime S.v).two_le (by omega) c₀ D.a (D.a + S.d.k0 + 1) (Fintype.card Φ)
    (c := -Real.log (rho Φ)) (by linarith) fun e he => ?_
  obtain ⟨T, hT, hT'⟩ := hc₀ (D.a + Z.n * e)
  obtain ⟨hfin, hcard⟩ := D.finite_orb hT'
  have : Fintype (orb S L e) := Fintype.ofFinite _
  set F := D.fam e
  have := hle e
  have hk : S.d.k0 < Z.n * e := by omega
  refine ⟨Site.win F.pr F.pr_surj (F.isOpen_ker D.hL) (fun g hg => F.pr_eq_one.2 hg) F.B,
    Site.win_surj _ _ _ _ _, (S.card_quot_le F.pr F.pr_surj F.B hT' fun g hg =>
      F.pr_mem_B.2 (F.mem_inn.2 fun i => D.inner_orb hg i.2)).trans hT, ?_, ?_⟩
  · rw [Site.win_ker, F.card_B, Nat.card_fun, Nat.card_eq_fintype_card (α := Φ)]
    exact Nat.pow_le_pow_right Fintype.card_pos (hcard.trans hT)
  · refine S.catches _ _ _ _ _ (D.hn.trans (dvd_mul_right _ _)) fun x y τ σ hP hx hy ho => (D.bound (by omega) hk hP hx hy
      ho).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [Real.rpow_def_of_pos hr0, Real.exp_le_exp, neg_neg]
    refine mul_le_mul_of_nonpos_left ?_ hlog.le
    have : ((5 * S.v.prime ^ (Z.n * e) : ℕ) : ℝ) ≤ Nat.card (Cycles (Tor.rr S.v (Z.n * e) τ)) := by
      exact_mod_cast hP.cycles hk
    rw [Nat.cast_mul, Nat.cast_pow, pow_mul] at this
    have : (0 : ℝ) ≤ ((S.v.prime : ℝ) ^ Z.n) ^ e := by positivity
    push_cast at *
    linarith

end NSite
end NL

end

end LayerPart.NA
