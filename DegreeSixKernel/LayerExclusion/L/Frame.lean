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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Tor
public import DegreeSixKernel.LayerExclusion.L.Inv
public import DegreeSixKernel.LayerExclusion.Gen
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Frames: coordinates on `G_v` in which a good pair is diagonal -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

open Matrix
open LayerExclusion.Mod (msg pl redv)

variable {Z : Setup} {v : Place}

/-- Reindexing `SL_n`. -/
abbrev rsl {d : ℕ} (v : Place) (r : Fin d ≃ Ix) : SLn d (Kv v) ≃* G6 v :=
  Matrix.SpecialLinearGroup.reindex _ r

theorem isDg_rsl {d : ℕ} (r : Fin d ≃ Ix) {g : SLn d (Kv v)} {x : Fin d → Kv v}
    (h : IsDiag g x) : IsDg (rsl v r g) fun i => x (r.symm i) := by
  change Matrix.reindex r r (g : Mat d (Kv v)) = _
  rw [h, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]; rfl

/-- A frame: coordinates on `G_v` indexed by `Ix`. -/
structure Frame (M : MatModel Z v) where
  r : Fin Z.n ≃ Ix
  k : G6 v
  hk : k ∈ Cg v 0

namespace Frame
variable {M : MatModel Z v} (F : Frame M)

/-- The coordinates. -/
def e : Z.Gv v ≃* G6 v := (M.e.trans (rsl v F.r)).trans (MulAut.conj F.k⁻¹)

theorem e_apply (g : Z.Gv v) : F.e g = F.k⁻¹ * rsl v F.r (M.e g) * F.k := by
  change F.k⁻¹ * rsl v F.r (M.e g) * F.k⁻¹⁻¹ = _
  rw [inv_inv]

theorem mem_Cg {n : ℕ} {g : Z.Gv v} : F.e g ∈ Cg v n ↔ Z.InK v n g := by
  rw [e_apply, ← M.mem_K, ← mem_Cg_iff F.r]
  refine ⟨fun h => ?_, conj_mem_Cg' F.hk⟩
  have := conj_mem_Cg F.hk h
  rwa [show F.k * (F.k⁻¹ * rsl v F.r (M.e g) * F.k) * F.k⁻¹ = rsl v F.r (M.e g) by group] at this

theorem symm_mem {n : ℕ} {g : G6 v} : Z.InK v n (F.e.symm g) ↔ g ∈ Cg v n := by
  rw [← F.mem_Cg, MulEquiv.apply_symm_apply]

/-- The coordinates on `D_v`. -/
def ψ (x : Z.Dv v) : M6 (Kv v) := mat F.k⁻¹ * (M.ψ x).submatrix F.r.symm F.r.symm * mat F.k

theorem mat_e (g : Z.Gv v) : mat (F.e g) = F.ψ (Z.lval g) := by
  rw [e_apply, ψ, ← M.e_eq]; rfl

theorem ψ_mul (x y : Z.Dv v) : F.ψ (x * y) = F.ψ x * F.ψ y := by
  rw [ψ, ψ, ψ, map_mul, ← submatrix_mul_equiv _ _ _ F.r.symm _]
  calc _ = mat F.k⁻¹ * (M.ψ x).submatrix F.r.symm F.r.symm * (mat F.k * mat F.k⁻¹) *
        (M.ψ y).submatrix F.r.symm F.r.symm * mat F.k := by rw [mat_mul_inv, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem ψ_one : F.ψ 1 = 1 := by
  rw [ψ, map_one, submatrix_one_equiv, mul_one, mat_inv_mul]

theorem mdp_ψ {x : Z.Dv v} (hx : Z.InOv v 0 x) : MDp 0 (F.ψ x) :=
  (MDp.mul_left (fun i j => Dp.vdeep.2 ((M.mem 0 x).1 hx _ _)) (mdp_of_sub (inv_mem F.hk))).mul_right
    (mdp_of_sub F.hk)

/-- Some frame. -/
def base (M : MatModel Z v) : Frame M :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, Z.six]; rfl), 1, one_mem _⟩

/-- The change of coordinates from `F` to `F'`. -/
def chg (F' : Frame M) : G6 v ≃* G6 v := F.e.symm.trans F'.e

theorem chg_e (F' : Frame M) (g : Z.Gv v) : F.chg F' (F.e g) = F'.e g := by
  change F'.e (F.e.symm (F.e g)) = _; rw [MulEquiv.symm_apply_apply]

theorem chg_mem (F' : Frame M) {n : ℕ} {g : G6 v} : F.chg F' g ∈ Cg v n ↔ g ∈ Cg v n :=
  F'.mem_Cg.trans F.symm_mem

/-- The cocharacter of one frame is conjugate by an element of `K_v` to that of another. -/
theorem exists_conj_bb (F' : Frame M) : ∃ w ∈ Cg v 0, ∀ n,
    w * F.chg F' (bb v n) = bb v n * w := by
  let τ : Ix ≃ Ix := F.r.symm.trans F'.r
  let R : G6 v ≃* G6 v := Matrix.SpecialLinearGroup.reindex _ τ
  have hR : ∀ g, R (rsl v F.r g) = rsl v F'.r g := fun g => sl_ext (Matrix.ext fun i j => by
    change (g : Mat Z.n (Kv v)) (F.r.symm (F.r (F'.r.symm i))) (F.r.symm (F.r (F'.r.symm j))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl)
  have hRk : R F.k ∈ Cg v 0 := mem_Cg0.2 fun i j => mem_Cg0.1 F.hk _ _
  have hch : ∀ g, F.chg F' g = (F'.k⁻¹ * R F.k) * R g * (F'.k⁻¹ * R F.k)⁻¹ := fun g => by
    obtain ⟨g, rfl⟩ := F.e.surjective g
    rw [chg_e, e_apply, e_apply, map_mul, map_mul, map_inv, hR]; group
  obtain ⟨u, hu, hu'⟩ := exists_perm_conj (v := v) τ.symm
  refine ⟨u * (F'.k⁻¹ * R F.k)⁻¹, mul_mem hu (inv_mem (mul_mem (inv_mem F'.hk) hRk)), fun n => ?_⟩
  have h : IsDg (R (bb v n)) fun i => bbd v n (τ.symm i) :=
    submatrix_diagonal_equiv (bbd v n) τ.symm
  rw [hch, show u * (F'.k⁻¹ * R F.k)⁻¹ * ((F'.k⁻¹ * R F.k) * R (bb v n) * (F'.k⁻¹ * R F.k)⁻¹) =
    u * R (bb v n) * (F'.k⁻¹ * R F.k)⁻¹ by group, hu' _ _ _ h (isDiag_bb n), mul_assoc]

end Frame

/-! ## Good pairs in coordinates -/

/-- The index of a plane and a line. -/
def ixE : Ix ≃ Fin 3 × Fin 2 where
  toFun i := (ipl i, if iln i then 1 else 0)
  invFun p := if p.1 = 0 then .inl (p.2 = 1) else .inr (p.1 = 2, p.2 = 1)
  left_inv := by decide
  right_inv := by decide

theorem ipl_ixE (i : Ix) : (ixE i).1 = ipl i := rfl

theorem iln_swI (i : Ix) : iln (swI i) = !iln i := by rcases i with a | ⟨p, b⟩ <;> rfl

theorem eq_swI {i j : Ix} (h1 : ipl i = ipl j) (h2 : (ixE i).2 ≠ (ixE j).2) : j = swI i := by
  revert i j; decide

theorem exists_order {A : Type*} (f : Fin 3 → A) (h : ∃ i j, f i ≠ f j) :
    ∃ π : Equiv.Perm (Fin 3), f (π 1) ≠ f (π 2) := by
  obtain ⟨i, j, h⟩ := h
  by_cases h1 : f 1 = f 2
  · have h0 : f 0 ≠ f 1 := fun h0 => h (by
      have : ∀ k, f k = f 0 := fun k => by fin_cases k; exacts [rfl, h0.symm, h1 ▸ h0.symm]
      rw [this i, this j])
    exact ⟨Equiv.swap 0 2, by simpa [Equiv.swap_apply_of_ne_of_ne] using Ne.symm h0⟩
  · exact ⟨1, h1⟩

theorem mem_of_isDg {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (hg : g ∈ Cg v 0) (i : Ix) :
    d i ∈ Ov v := isDiag_apply h i ▸ mem_Cg0.1 hg i i

/-- A unit of `ℤ_v` from a diagonal entry. -/
def ouOf {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (hg : g ∈ Cg v 0) (i : Ix) : OU v :=
  mkOU (d i) (mem_of_isDg h hg i) (mem_of_isDg (isDiag_inv h) (inv_mem hg) i) (isDiag_ne h i)

theorem not_dp_of {x : Kv v} (h : ¬ VDeep v 1 x) : ¬ Dp v 1 x := fun h' => h (Dp.vdeep.1 h')

theorem rd_intCast (z : ℤ) : rd (z : Kv v) = z := by
  cases z with
  | ofNat n => simpa using rd_natCast (v := v) n
  | negSucc n =>
    have := rd_sub (v := v) (zero_mem _) (natCast_mem _ (n + 1))
    rw [zero_sub, rd_zero, rd_natCast, zero_sub] at this
    rw [Int.cast_negSucc, Int.cast_negSucc]; exact this

theorem not_isSquare_rd {x : Kv v} (h : NonSqMod v x) : ¬ IsSquare (rd x) := by
  rintro ⟨y, hy⟩
  have hx : x ∈ Ov v := Dp.zero_iff.1 (Dp.vdeep.2 h.1)
  have hy' : (y.val : Kv v) ∈ Ov v := natCast_mem _ _
  refine h.2.2 ⟨y.val, Dp.vdeep.1 (Dp.zero_iff.2 hy'), (Dp.vdeep (n := 1)).1 ?_⟩
  rw [← rd_eq_iff (pow_mem hy' 2) hx, rd_pow hy', rd_natCast, ZMod.natCast_zmod_val, hy, sq]

/-- A good pair in coordinates. -/
structure GPair {M : MatModel Z v} (I : Invol Z) (t ε : Z.Gamma) where
  F : Frame M
  l : Fin 3 → OU v
  e : Fin 3 → OU v
  he : e 0 * e 1 * e 2 = 1
  κ : Ix → OU v
  ht : F.e (Z.toLoc v t) = Tor.emb v (Tor.ofT l)
  hε : F.e (Z.toLoc v ε) = Tor.emb v (Tor.ofE e he)
  hκ : F.ψ (Z.loc v I.s) = swM fun i => uval (κ i)
  no_neg : ∀ m : ℕ, ¬ ∀ i, rd (uval (l i)) ^ m = -1
  sq_ne : rd (uval (e 1)) ^ 2 ≠ rd (uval (e 2)) ^ 2

theorem inK_gam (W : Ctx Z) (g : Z.Gamma) (v : Place) : Z.InK v 0 (Z.toLoc v g) :=
  W.comp_gam g v ▸ W.mem_K1.1 (W.gam g).2 v

/-- The frame of a good pair. -/
def Frame.ofGood (M : MatModel Z v) (r : Fin Z.n ≃ Ix) {k : SLn Z.n (Kv v)} (hk : SLCong 0 k) :
    Frame M := ⟨r, rsl v r k, (mem_Cg_iff r).2 hk⟩

theorem Frame.ofGood_e (M : MatModel Z v) (r : Fin Z.n ≃ Ix) {k : SLn Z.n (Kv v)}
    (hk : SLCong 0 k) (g : Z.Gv v) : (Frame.ofGood M r hk).e g = rsl v r (k⁻¹ * M.e g * k) := by
  rw [Frame.e_apply, map_mul, map_mul, map_inv]; rfl

theorem Frame.ofGood_ψ (M : MatModel Z v) (r : Fin Z.n ≃ Ix) {k : SLn Z.n (Kv v)}
    (hk : SLCong 0 k) (x : Z.Dv v) (i j : Ix) : (Frame.ofGood M r hk).ψ x i j =
      (((k⁻¹ : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) * M.ψ x * (k : Mat Z.n (Kv v))) (r.symm i) (r.symm j) := by
  have : (Frame.ofGood M r hk).ψ x = ((((k⁻¹ : SLn Z.n (Kv v)) : Mat Z.n (Kv v)) * M.ψ x *
      (k : Mat Z.n (Kv v)))).submatrix r.symm r.symm := by
    rw [← submatrix_mul_equiv _ _ r.symm r.symm r.symm,
      ← submatrix_mul_equiv _ _ r.symm r.symm r.symm]
    change mat (rsl v r k)⁻¹ * _ * _ = _
    rw [← map_inv]; rfl
  rw [this]; rfl

/-- The coordinates on `D_v` as a ring homomorphism. -/
def Frame.ψh {M : MatModel Z v} (F : Frame M) : Z.Dv v →+* M6 (Kv v) where
  toFun := F.ψ
  map_one' := F.ψ_one
  map_mul' := F.ψ_mul
  map_zero' := by rw [ψ, map_zero]; simp
  map_add' x y := by rw [ψ, ψ, ψ, map_add, ← add_mul, ← mul_add]; rfl

theorem Frame.ψ_natCast {M : MatModel Z v} (F : Frame M) (n : ℕ) :
    F.ψ (n : Z.Dv v) = n := map_natCast F.ψh n

theorem exists_kap {M : MatModel Z v} (F : Frame M) (I : Invol Z) (hr : ¬ (v.prime : ℤ) ∣ I.r)
    (hsw : F.ψ (Z.loc v I.s) = swM fun i => F.ψ (Z.loc v I.s) i (swI i)) :
    ∃ κ : Ix → OU v, F.ψ (Z.loc v I.s) = swM fun i => uval (κ i) := by
  have hAint : MDp 0 (F.ψ (Z.loc v I.s)) := F.mdp_ψ (inOv_loc I.mem)
  have hBint : MDp 0 (F.ψ (Z.loc v (-I.s))) := F.mdp_ψ (inOv_loc (neg_mem I.mem))
  have hden : ¬ v.prime ∣ Inv.den I := fun h => hr (Int.ofNat_dvd_left.2 h)
  have hnd : ∀ i, ¬ Dp v 1 (F.ψ (Z.loc v I.s) i (swI i)) := fun i h => by
    have h1 : (F.ψ (Z.loc v I.s) * F.ψ (Z.loc v (-I.s))) i i = ((Inv.den I : ℕ) : Kv v) := by
      rw [← Frame.ψ_mul, ← map_mul, Inv.sq', map_natCast, Frame.ψ_natCast, ← nsmul_one]; simp
    rw [hsw, swM_mul] at h1
    have h2 := h.mul_right (Dp.zero_iff.1 (hBint (swI i) i))
    rw [h1, dp_natCast_iff, pow_one] at h2
    exact hden h2
  exact ⟨fun i => mkOU _ (Dp.zero_iff.1 (hAint _ _))
    (inv_mem_of_not_dp (Dp.zero_iff.1 (hAint _ _)) (hnd i)) (ne_zero_of_not_dp (hnd i)), hsw⟩

theorem exists_ou {g : G6 v} {d : Ix → Kv v} (h : IsDg g d) (hg : g ∈ Cg v 0) :
    ∃ u : Ix → OU v, ∀ i, uval (u i) = d i := ⟨ouOf h hg, fun _ => rfl⟩

theorem ixE_symm (i : Fin 3) : ipl (ixE.symm (i, 0)) = i ∧ iln (ixE.symm (i, 0)) = false := by
  revert i; decide

theorem eig6_ixE (l : Fin 3 → Kv v) (π : Equiv.Perm (Fin 3)) (i : Ix) :
    eig6 l (π (ipl i), (ixE i).2) = if iln i then (l (π (ipl i)))⁻¹ else l (π (ipl i)) := by
  cases h : iln i <;> simp [eig6, ixE, h]

theorem exists_gpair (W : Ctx Z) (M : MatModel Z v) (h4 : v.prime % 4 = 1)
    (hr : ¬ (v.prime : ℤ) ∣ W.I.r) {t ε : Z.Gamma} {σ : Fin 3 × Fin 2 ≃ Fin Z.n}
    {k : SLn Z.n (Kv v)} {l e : Fin 3 → Kv v} (H : GoodAt W.I M t ε σ k l e) :
    Nonempty (GPair (M := M) W.I t ε) := by
  have he0 : ∃ E0 : Fin 3 → OU v, ∀ i, uval (E0 i) = e i := by
    let r0 : Fin Z.n ≃ Ix := σ.symm.trans ixE.symm
    have hg := (Frame.ofGood M r0 H.int).mem_Cg.2 (inK_gam W ε v)
    rw [Frame.ofGood_e] at hg
    obtain ⟨u, hu⟩ := exists_ou (isDg_rsl r0 H.diag_e) hg
    refine ⟨fun i => u (ixE.symm (i, 0)), fun i => ?_⟩
    change uval (u _) = _
    rw [hu]; simp [r0]
  obtain ⟨E0, hE0⟩ := he0
  obtain ⟨π, hπ⟩ := exists_order (fun i => rd (e i) ^ 2) (LayerExclusion.Gen.exists_sq_ne h4
    (by rw [← hE0, ← hE0, ← hE0, ← rd_mul (uval_mem _) (uval_mem _),
      ← rd_mul (mul_mem (uval_mem _) (uval_mem _)) (uval_mem _), hE0, hE0, hE0,
      H.prod, rd_one]) (H.nonsq.imp fun i => not_isSquare_rd))
  let τ : Ix ≃ Fin 3 × Fin 2 := ixE.trans (Equiv.prodCongr π (Equiv.refl _))
  let r : Fin Z.n ≃ Ix := (τ.trans σ).symm
  let F : Frame M := Frame.ofGood M r H.int
  have hF : ∀ g, F.e g = rsl v r (k⁻¹ * M.e g * k) := Frame.ofGood_e M r H.int
  have ht : IsDg (F.e (Z.toLoc v t)) fun i =>
      if iln i then (l (π (ipl i)))⁻¹ else l (π (ipl i)) := by
    rw [hF]
    refine (isDg_rsl r H.diag_t).trans (congrArg diagonal (funext fun i => ?_))
    change eig6 l (σ.symm (σ (π (ipl i), (ixE i).2))) = _
    rw [Equiv.symm_apply_apply, eig6_ixE]
  have he : IsDg (F.e (Z.toLoc v ε)) fun i => e (π (ipl i)) := by
    rw [hF]
    refine (isDg_rsl r H.diag_e).trans (congrArg diagonal (funext fun i => ?_))
    change e (σ.symm (σ (π (ipl i), (ixE i).2))).1 = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨L0, hL0⟩ := exists_ou ht (F.mem_Cg.2 (inK_gam W t v))
  let L : Fin 3 → OU v := fun i => L0 (ixE.symm (i, 0))
  have hL : ∀ i, uval (L i) = l (π i) := fun i => by
    change uval (L0 _) = _
    rw [hL0, (ixE_symm i).1, (ixE_symm i).2]; rfl
  let E : Fin 3 → OU v := fun i => E0 (π i)
  have hE : E 0 * E 1 * E 2 = 1 := uval_inj (by
    have : ∏ i, e (π i) = ∏ i, e i := Equiv.prod_comp π e
    rw [Fin.prod_univ_three, Fin.prod_univ_three, H.prod] at this
    rw [map_mul, map_mul, map_one, hE0, hE0, hE0]; exact this)
  have hsw : F.ψ (Z.loc v W.I.s) = swM fun i => F.ψ (Z.loc v W.I.s) i (swI i) := by
    refine Matrix.ext fun i j => ?_
    change _ = if j = swI i then F.ψ (Z.loc v W.I.s) i (swI i) else 0
    split_ifs with h
    · rw [h]
    · by_contra h0
      rw [Frame.ofGood_ψ] at h0
      obtain ⟨h1, h2⟩ := H.swap (τ i) (τ j) h0
      exact h (eq_swI (π.injective h1) h2)
  obtain ⟨κ, hκ⟩ := exists_kap F W.I hr hsw
  refine ⟨⟨F, L, E, hE, κ, ?_, ?_, hκ, fun m hm => ?_, ?_⟩⟩
  · refine sl_ext (ht.trans (congrArg diagonal (funext fun i => ?_)))
    change _ = (Tor.ofT L).ent i
    rw [Tor.ent_ofT, hL]
  · refine sl_ext (he.trans (congrArg diagonal (funext fun i => ?_)))
    exact (hE0 _).symm
  · obtain ⟨i, hi⟩ := H.no_neg m
    have := hm (π.symm i)
    have hl : l i ∈ Ov v := by simpa [hL] using uval_mem (L (π.symm i))
    rw [hL, Equiv.apply_symm_apply] at this
    refine not_dp_of hi ((rd_eq_zero_iff (add_mem (pow_mem hl m) (one_mem _))).1 ?_)
    rw [rd_add (pow_mem hl m) (one_mem _), rd_pow hl, rd_one, this, neg_add_cancel]
  · rw [hE0, hE0]; exact hπ

namespace GPair
variable {M : MatModel Z v} {I : Invol Z} {t ε : Z.Gamma} (G : GPair (M := M) I t ε)

/-- `t` in coordinates. -/
def τ : Tor v := Tor.ofT G.l
/-- `ε` in coordinates. -/
def σ : Tor v := Tor.ofE G.e G.he

/-- `c` in coordinates. -/
def c : G6 v →* G6 v := G.F.e.toMonoidHom.comp ((Inv.cV I v).comp G.F.e.symm.toMonoidHom)

theorem c_e (g : Z.Gv v) : G.c (G.F.e g) = G.F.e (Inv.cV I v g) := by
  change G.F.e (Inv.cV I v (G.F.e.symm (G.F.e g))) = _; rw [MulEquiv.symm_apply_apply]

theorem c_eq {g g' : G6 v} (h : (swM fun i => uval (G.κ i)) * mat g = mat g' * swM fun i => uval (G.κ i)) :
    G.c g = g' := by
  obtain ⟨g, rfl⟩ := G.F.e.surjective g
  rw [c_e]
  apply sl_ext
  rw [Frame.mat_e, ← G.hκ] at h
  rw [Frame.mat_e, Inv.lval_cV, Frame.ψ_mul, Frame.ψ_mul, h, mul_assoc, ← Frame.ψ_mul, ← map_mul,
    mul_inv_cancel₀ (Inv.s_ne I), map_one, Frame.ψ_one, mul_one]

theorem c_un (x : Vc v) : G.c (un x) = un (swV G.κ x) := G.c_eq (swM_mul_un _ x)

theorem c_bb (n : ℕ) : G.c (bb v n) = bb v n := G.c_eq (swM_mul_bb _ n)

theorem c_mem {n : ℕ} {g : G6 v} (hr : ¬ (v.prime : ℤ) ∣ I.r) (h : g ∈ Cg v n) : G.c g ∈ Cg v n := by
  refine G.F.mem_Cg.2 (Inv.inK_cV I ?_)
  rw [Inv.loss_eq_zero I hr, zero_add]; exact G.F.symm_mem.2 h

/-- **Lemma 20(b)** for a good pair. -/
theorem family {n : ℕ} (hv : 30 ≤ v.prime) (hn : 1 ≤ n) (x : Xi v n) :
    ∃ (d : Fin 3 → RU v n) (S : Finset (Xi v n)),
      v.prime ^ (n - 1) ≤ 16 * S.card ∧
      IsQuadFamily (Tor.rr n G.τ) (Tor.rr n G.σ) (swp (kapR n G.κ)) S ∧
      (∀ y ∈ S, ∃ z : RU v n, redv v.prime hn (z : ZMod (v.prime ^ n)) = 1 ∧
        y = scl (z ^ 3) * (tor d * x)) ∧
      ∀ k : ℕ, Tor.rr n G.τ ^ k = 1 → Tor.emb v (G.τ ^ k) ∈ Cg v n := by
  obtain ⟨d, S, h1, h2, h3, h4⟩ := exists_family hv hn (fun i => ru n (G.l i))
    (fun i => ru n (G.e i)) (kapR n G.κ) (by simpa only [redv_ru] using G.no_neg)
    (by simpa only [redv_ru] using G.sq_ne) x
  rw [τ, σ, Tor.rr_ofT, Tor.rr_ofE]
  refine ⟨d, S, h1, h2, h3, fun k hk => ?_⟩
  have : G.τ ^ k = Tor.ofT (G.l ^ k) := Subtype.ext (funext fun i => by
    change msg (G.l (ipl i)) (iln i) ^ k = msg (G.l (ipl i) ^ k) (iln i)
    cases iln i <;> simp [msg])
  rw [← τ, this, Tor.ofT_mem_iff, ← h4 k hk]
  funext i; simp

theorem cyc_swp (n : ℕ) (x y : Xi v n) (h : cyc (Tor.rr n G.τ) x = cyc (Tor.rr n G.τ) y) :
    cyc (Tor.rr n G.τ) (swp (kapR n G.κ) x) = cyc (Tor.rr n G.τ) (swp (kapR n G.κ) y) := by
  rw [τ, Tor.rr_ofT] at *; exact LayerExclusion.L.cyc_swp _ _ x y h

end GPair

end

end LayerExclusion.L
end
