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

public import ThinPart.Shared.Tor.Loc

@[expose] public section

set_option linter.all false

/-!
# Fitting a translation of the torus

`Fit R w v a` says that `a` differs at `w` from a point of the torus of divisor `v` by an
integral element on the left. We collect the behaviour of depths of torus points, the action
of the Galois group, and rational points of the torus supported on one orbit of primes.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Torus NumberField

noncomputable section

/-! ### Divisors of torus points -/

section Dv
variable {L : Type} [Field L] [NumberField L] {r : ℕ}

theorem dvOf_mul (z z' : Fin r → Lˣ) (w : Pm L) : dvOf (z * z') w = dvOf z w + dvOf z' w :=
  funext fun _ => ou_mul _ _

theorem dvOf_inv (z : Fin r → Lˣ) (w : Pm L) : dvOf z⁻¹ w = -dvOf z w := funext fun _ => ou_inv _

theorem dvOf_one (w : Pm L) : dvOf (1 : Fin r → Lˣ) w = 0 := funext fun _ => ou_one

theorem dvOf_pow (z : Fin r → Lˣ) (n : ℕ) (w : Pm L) : dvOf (z ^ n) w = n • dvOf z w := by
  induction n with
  | zero => rw [pow_zero, zero_smul, dvOf_one]
  | succ n ih => rw [pow_succ, dvOf_mul, ih, succ_nsmul]

theorem dvOf_cw (u : Lˣ) (v : Fin r → ℤ) (w : Pm L) : dvOf (cw u v) w = ou w u • v :=
  funext fun j => by rw [dvOf, cw, ou_zpow, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem ev_cw (S : RSys) (u : Lˣ) (v : Fin S.r → ℤ) (w : Pm L) (i : Fin S.m) :
    S.ev (dvOf (cw u v) w) i = ou w u * S.ev v i := by
  rw [dvOf_cw, ev_smul']

theorem ev_nsmul (S : RSys) (n : ℕ) (v : Fin S.r → ℤ) (i : Fin S.m) :
    S.ev (n • v) i = n * S.ev v i := by
  rw [RSys.ev_int, RSys.ev_int, mulVec_smul]; rfl

theorem ev_zero' (S : RSys) (i : Fin S.m) : S.ev (0 : Fin S.r → ℤ) i = 0 := by
  rw [RSys.ev_int, mulVec_zero]; rfl

theorem ev_gen_ne (S : RSys) (i : Fin S.m) : S.ev S.gen i ≠ 0 := fun e =>
  (gen_reg (S := S) (F := ℚ)).2 i (by rw [ev_cst, e, Int.cast_zero])

/-- The support of a divisor with a principal multiple is finite. -/
theorem finite_supp {δ : Div L r} {j : ℕ} (hj : 0 < j) {z : Fin r → Lˣ} (hz : dvOf z = j • δ) :
    {w | δ w ≠ 0}.Finite := by
  obtain ⟨n, hn, h⟩ := Ev.all fun l => Ev.unit (z l)
  refine (pms L hn).finite_toSet.subset fun w hw => (mem_pms hn).2 (by_contra fun hd => hw ?_)
  have : dvOf z w = 0 := funext (h w hd)
  rw [hz] at this
  funext l
  have := congrFun this l
  simpa [hj.ne'] using this

end Dv

/-! ### Depths of torus points -/

section Fr
variable {S : RSys} {D : ℕ} {L : Type} [Field L] [NumberField L] {c : Bracket D L}
  (R : RFr S c)

/-- The frame and its dual have depth at least `-l` at `w`. -/
def Fb (w : Pm L) (l : ℤ) : Prop := ∀ a, Dv w (-l) (R.v a) ∧ Dv w (-l) (R.w a)

theorem ev_fb : Ev L fun w => Fb R w 0 :=
  (Ev.all fun a => (ev_dv (R.v a)).and (ev_dv (R.w a))).mono fun _ h a => by
    rw [neg_zero]; exact h a

theorem exists_fb : ∃ l : ℕ, ∀ w, Fb R w l := by
  obtain ⟨l, h⟩ := exists_bd fun p : S.Ix × Fin D × Bool =>
    if p.2.2 then R.v p.1 p.2.1 else R.w p.1 p.2.1
  exact ⟨l, fun w a => ⟨fun b => by simpa using h w (a, b, true),
    fun b => by simpa using h w (a, b, false)⟩⟩

variable {R} {w : Pm L} {l i e : ℤ}

theorem Fb.dg (F : Fb R w l) {d : S.Ix → L} (h : ∀ a, Dp w i (d a)) :
    Dm w (i - 2 * l) (R.dg d) :=
  dm_sum _ fun a _ => Dm.smul' (h a) (dm_vecMulVec (F a).1 (F a).2) (by omega)

theorem Fb.le (F : Fb R w l) {z : Fin S.r → Lˣ} (h : Dm w i (R.T z : Mat D L)) (i' : Fin S.m) :
    i - 2 * l ≤ S.ev (dvOf z w) i' := by
  have := dp_dot (F (.inr i')).2 (h.mulVec (F (.inr i')).1)
  rw [T_e] at this
  change Dp w _ (R.co (.inr i') (_ • R.v (.inr i'))) at this
  rw [map_smul, DBas.co_v_self, smul_eq_mul, mul_one] at this
  rw [ev_dvOf]
  exact ((dp_iff (Units.ne_zero _)).1 this).trans' (by omega)

theorem Fb.T (F : Fb R w l) (he : 0 ≤ e) {z : Fin S.r → Lˣ}
    (h : ∀ i, -e ≤ S.ev (dvOf z w) i) : Dm w (-e - 2 * l) (R.T z : Mat D L) := by
  rw [coe_T]
  refine F.dg fun a => ?_
  rcases a with j | i
  · rw [tor_inl]; exact (dp_one w).mono (by omega)
  · have := h i; rw [ev_dvOf] at this; exact (dp_ou w _).mono this

theorem Fb.cg (F : Fb R w l) {z : Fin S.r → Lˣ}
    (h : ∀ j, Dp w i (((mono z (S.A j) : Lˣ) : L) - 1)) : Cg w (i - 2 * l) (R.T z) := by
  rw [Cg, coe_T, ← R.dg_one, DBas.dg_sub]
  refine F.dg fun a => ?_
  rcases a with j | i
  · simpa using dp_zero w i
  · exact h i

theorem ev_dvOf_inv (z : Fin S.r → Lˣ) (w : Pm L) (i : Fin S.m) :
    S.ev (dvOf z⁻¹ w) i = -S.ev (dvOf z w) i := by rw [ev_dvOf, ev_dvOf, mono_inv, ou_inv]

theorem ev_dvOf_mul (z z' : Fin S.r → Lˣ) (w : Pm L) (i : Fin S.m) :
    S.ev (dvOf (z * z') w) i = S.ev (dvOf z w) i + S.ev (dvOf z' w) i := by
  rw [ev_dvOf, ev_dvOf, ev_dvOf, mono_mul, ou_mul]

/-- A torus point with all powers of bounded depth has trivial divisor. -/
theorem Fb.eq_zero (F : Fb R w l) {z : Fin S.r → Lˣ}
    (h : ∀ n : ℕ, Dm w i ((R.T z ^ n : (Mat D L)ˣ) : Mat D L) ∧
      Dm w i (((R.T z)⁻¹ ^ n : (Mat D L)ˣ) : Mat D L)) : dvOf z w = 0 := by
  have key : ∀ z : Fin S.r → Lˣ, (∀ n : ℕ, Dm w i ((R.T z ^ n : (Mat D L)ˣ) : Mat D L)) →
      ∀ j, 0 ≤ dvOf z w j := fun z h j => by
    by_contra! hj
    have := F.le (z := z ^ (2 * l - i + 1).toNat) (by rw [map_pow]; exact h _) (S.s j)
    rw [RSys.ev_s, dvOf_pow, Pi.smul_apply, nsmul_eq_mul] at this
    have h1 := Int.self_le_toNat (2 * l - i + 1)
    have h2 : (0 : ℤ) ≤ (2 * l - i + 1).toNat := by omega
    nlinarith
  funext j
  have h1 := key z (fun n => (h n).1) j
  have h2 := key z⁻¹ (fun n => by rw [map_inv]; exact (h n).2) j
  rw [dvOf_inv, Pi.neg_apply] at h2
  rw [Pi.zero_apply]; omega

theorem Fb.ig (F : Fb R w 0) {z : Fin S.r → Lˣ} (h : dvOf z w = 0) : Ig w (R.T z) := by
  have key : ∀ z : Fin S.r → Lˣ, dvOf z w = 0 → Dm w 0 (R.T z : Mat D L) := fun z h => by
    simpa using F.T le_rfl (z := z) fun i => by rw [h, ev_zero']; rfl
  exact ⟨key z h, by rw [← map_inv]; exact key _ (by rw [dvOf_inv, h, neg_zero])⟩

theorem Fb.eq_zero' (F : Fb R w 0) {z : Fin S.r → Lˣ} (h : Ig w (R.T z)) : dvOf z w = 0 :=
  funext fun j => by
    have h1 := F.le h.1 (S.s j)
    have h2 := F.le (z := z⁻¹) (by rw [map_inv]; exact h.2) (S.s j)
    rw [ev_dvOf_inv] at h2
    rw [RSys.ev_s] at h1 h2
    rw [Pi.zero_apply]; omega

/-! ### Fitting -/

variable (R) in
/-- `a` differs at `w` from a torus point of divisor `v` by an integral element on the
left. -/
def Fit (w : Pm L) (v : Fin S.r → ℤ) (a : (Mat D L)ˣ) : Prop :=
  ∃ t, dvOf t w = v ∧ Ig w (a * (R.T t)⁻¹)

theorem fit_zero {a : (Mat D L)ˣ} (h : Ig w a) : Fit R w 0 a :=
  ⟨1, dvOf_one w, by rwa [map_one, inv_one, mul_one]⟩

/-- A bound for the orders of the roots. -/
def Sz (S : RSys) (E : ℕ) (v : Fin S.r → ℤ) : Prop := ∀ i, -(E : ℤ) ≤ S.ev v i ∧ S.ev v i ≤ E

theorem exists_sz (S : RSys) {ι : Type} (s : Finset ι) (v : ι → Fin S.r → ℤ) :
    ∃ E : ℕ, ∀ x ∈ s, Sz S E (v x) :=
  ⟨s.sup fun x => univ.sup fun i => (S.ev (v x) i).natAbs, fun x hx i => by
    have : (S.ev (v x) i).natAbs ≤ s.sup fun x => univ.sup fun i => (S.ev (v x) i).natAbs :=
      (le_sup (f := fun i => (S.ev (v x) i).natAbs) (mem_univ i)).trans
        (le_sup (f := fun x => univ.sup fun i => (S.ev (v x) i).natAbs) hx)
    omega⟩

theorem Fit.mul_right {E : ℕ} {v : Fin S.r → ℤ} {a b : (Mat D L)ˣ} (F : Fb R w 0)
    (hE : Sz S E v) (h : Fit R w v a) (hb : Cg w (2 * E + 1) b) : Fit R w v (a * b) := by
  obtain ⟨t, rfl, h⟩ := h
  refine ⟨t, rfl, ?_⟩
  have h1 := F.T (e := E) (z := t) (by omega) fun i => (hE i).1
  have h2 := F.T (e := E) (z := t⁻¹) (by omega) fun i => by
    rw [ev_dvOf_inv]; have := (hE i).2; omega
  rw [map_inv] at h2
  have h3 : Cg w 1 (R.T t * b * (R.T t)⁻¹) := by
    have := (h1.mul hb).mul' h2 (l := 1) (by omega)
    rwa [mul_sub, sub_mul, mul_one, Units.mul_inv] at this
  rw [show a * b * (R.T t)⁻¹ = a * (R.T t)⁻¹ * (R.T t * b * (R.T t)⁻¹) by group]
  exact h.mul (h3.ig le_rfl)

theorem Fit.mul_left {v : Fin S.r → ℤ} {a b : (Mat D L)ˣ} (h : Fit R w v a)
    (hb : Ig w b) : Fit R w v (b * a) :=
  let ⟨t, e, h⟩ := h
  ⟨t, e, by rw [mul_assoc]; exact hb.mul h⟩

/-- A close approximation of a torus point fits. -/
theorem exists_fit_of_apx {H : Subgroup (Mat D L)ˣ} {t : Fin S.r → Lˣ}
    (h : Apx w H (R.T t)) : ∃ a ∈ H, Fit R w (dvOf t w) a := by
  obtain ⟨l, hl⟩ := exists_dm w (((R.T t)⁻¹ : (Mat D L)ˣ) : Mat D L)
  obtain ⟨a, ha, e⟩ := h.int (1 - l)
  refine ⟨a, ha, t, rfl, Cg.ig (i := 1) ?_ le_rfl⟩
  have := e.mul' hl (l := 1) (by omega)
  rwa [sub_mul, Units.mul_inv] at this

theorem Fit.cju (F : Fb R w 0) {v : Fin S.r → ℤ} {a : (Mat D L)ˣ} (h : Fit R w v a)
    {z : Fin S.r → Lˣ} (hz : dvOf z w = 0) : Dm w 0 (cju a (R.T z : Mat D L)) := by
  obtain ⟨t, -, h⟩ := h
  have := dm_cju h (F.ig hz).1
  rwa [cju_mul_left, (cju_eq_self _).2 (show Commute (((R.T t)⁻¹ : (Mat D L)ˣ) : Mat D L)
    (R.T z) from ((Commute.all t z).map R.T).inv_left.map (Units.coeHom _))] at this

theorem Fit.sub (F : Fb R w 0) {v v' : Fin S.r → ℤ} {a a' d : (Mat D L)ˣ} (h : Fit R w v a)
    (h' : Fit R w v' a') (hd : Ig w d) {z : Fin S.r → Lˣ} (hz : a⁻¹ * d * a' = R.T z) :
    dvOf z w = v' - v := by
  obtain ⟨t, rfl, h⟩ := h
  obtain ⟨t', rfl, h'⟩ := h'
  have := F.eq_zero' (z := t * z * t'⁻¹) (by
    rw [map_mul, map_mul, map_inv, ← hz,
      show R.T t * (a⁻¹ * d * a') * (R.T t')⁻¹ = (a * (R.T t)⁻¹)⁻¹ * d * (a' * (R.T t')⁻¹) by
        group]
    exact (h.inv.mul hd).mul h')
  rw [dvOf_mul, dvOf_mul, dvOf_inv] at this
  rw [← sub_eq_zero, ← this]; abel

end Fr

/-! ### The Galois action -/

section Gal
variable {D : ℕ} {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {c : Bracket D k} {hc : IsSemisimple c} {g : Mat D k} (G : GTor hc L g)

variable (L) in
/-- Base change from `k` to `L`. -/
abbrev up : (Mat D k)ˣ →* (Mat D L)ˣ := bc (algebraMap k L)

/-- The action of `σ` on invertible matrices. -/
abbrev gl (σ : L ≃ₐ[k] L) : (Mat D L)ˣ →* (Mat D L)ˣ := bc (σ : L →+* L)

theorem gl_up (σ : L ≃ₐ[k] L) (a : (Mat D k)ˣ) : gl σ (up L a) = up L a :=
  Units.ext (gal_map σ _)

theorem gl_T (σ : L ≃ₐ[k] L) (z : Fin G.S.r → Lˣ) : gl σ (G.R.T z) = G.R.T (G.tw σ z) :=
  Units.ext (G.map_T σ z)

theorem ig_gl (σ : L ≃ₐ[k] L) (w : Pm L) (a : (Mat D L)ˣ) : Ig (mv σ w) (gl σ a) ↔ Ig w a := by
  rw [Ig, Ig, ← map_inv]; exact and_congr (dm_mv σ w 0 _) (dm_mv σ w 0 _)

theorem ev_tw (σ : L ≃ₐ[k] L) (z : Fin G.S.r → Lˣ) (w : Pm L) (i : Fin G.S.m) :
    G.S.ev (dvOf (G.tw σ z) (mv σ w)) (G.π σ i) = G.S.ev (dvOf z w) i := by
  rw [ev_dvOf, ev_dvOf]
  change ord _ ((monoM G.S.A (G.tw σ z) (G.π σ i) : Lˣ) : L) = _
  rw [G.monoM_tw]; exact ord_mv σ w _

/-- The divisors of a multiple of `δ` are equivariant. -/
theorem ev_mv {δ : Div L G.S.r} {j : ℕ} (hj : 0 < j) {z : Fin G.S.r → Lˣ} (hz : G.Rat' z)
    (e : dvOf z = j • δ) (σ : L ≃ₐ[k] L) (w : Pm L) (i : Fin G.S.m) :
    G.S.ev (δ (mv σ w)) (G.π σ i) = G.S.ev (δ w) i := by
  have := ev_tw G σ z w i
  rw [(G.tw_eq_iff σ z).2 (hz σ), e, Pi.smul_apply, Pi.smul_apply, ev_nsmul, ev_nsmul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hj.ne') this

theorem Fit.mv {δ : Div L G.S.r}
    (hδ : ∀ σ w i, G.S.ev (δ (mv σ w)) (G.π σ i) = G.S.ev (δ w) i) (σ : L ≃ₐ[k] L) {w : Pm L}
    {a : (Mat D k)ˣ} (h : Fit G.R w (δ w) (up L a)) : Fit G.R (mv σ w) (δ (mv σ w)) (up L a) := by
  obtain ⟨t, e, h⟩ := h
  refine ⟨G.tw σ t, G.S.ev_inj (funext fun i => ?_), ?_⟩
  · obtain ⟨i, rfl⟩ := (G.π σ).surjective i
    rw [ev_tw, hδ, e]
  rw [← gl_up σ a, ← gl_T, ← map_inv (gl σ), ← map_mul (gl σ)]
  exact (ig_gl σ w _).2 h

/-! ### Rational points supported on one orbit -/

variable [IsGalois k L]

theorem ev_nrm (z : Fin G.S.r → Lˣ) (w : Pm L) (i : Fin G.S.m) :
    G.S.ev (dvOf (nrm G z) w) i = ∑ σ : L ≃ₐ[k] L, G.S.ev (dvOf (G.tw σ z) w) i := by
  simp only [ev_dvOf, nrm, mono_prod, ou_prod]

theorem mv_inv_mv (σ : L ≃ₐ[k] L) (w : Pm L) : mv σ (mv σ⁻¹ w) = w := by
  rw [← mv_mul, mul_inv_cancel, mv_one]

/-- A rational point of the torus at which every root has nonzero order at `w`, and which is
congruent to `1` modulo `N` outside the orbit of `w`. -/
theorem exists_sunit {w : Pm L} (hw : Split k w) {N : ℕ} (hN : 0 < N) :
    ∃ s : Fin G.S.r → Lˣ, G.Rat' s ∧ (∀ i, G.S.ev (dvOf s w) i ≠ 0) ∧
      ∀ w', ¬ Orb k w w' → ∀ i, mono s (G.S.A i) ∈ unG {w'} N := by
  obtain ⟨a, ha, haw, hoff⟩ := exists_gen w
  obtain ⟨n, hn, hu⟩ := exists_pow_unG ha hN
  set u := Units.mk0 (a : L) (by simpa using ha) ^ n with hudef
  have hu0 : ou w u ≠ 0 := by
    have h1 := ord_coe_pos ha haw
    rw [hudef, ou, Units.val_pow_eq_pow_val, Units.val_mk0, ord_pow (by simpa using ha)]
    positivity
  refine ⟨nrm G (cw u G.S.gen), rat'_nrm G _, fun i => ?_, fun w' hw' i => ?_⟩
  · rw [ev_nrm, sum_eq_single (1 : L ≃ₐ[k] L)]
    · have := ev_tw G 1 (cw u G.S.gen) w i
      rw [mv_one, map_one, Equiv.Perm.one_apply] at this
      rw [this, ev_cw]; exact mul_ne_zero hu0 (ev_gen_ne _ i)
    · intro σ _ hσ
      obtain ⟨i, rfl⟩ := (G.π σ).surjective i
      have := ev_tw G σ (cw u G.S.gen) (mv σ⁻¹ w) i
      rw [mv_inv_mv] at this
      rw [this, ev_cw, (hu _ (hoff _ (mv_ne hw (inv_ne_one.2 hσ)))).1, zero_mul]
    · simp
  · rw [nrm, mono_prod]
    refine prod_mem fun σ _ => ?_
    have hne : mv σ⁻¹ w' ≠ w := fun e => hw' ⟨σ, by rw [← e, mv_inv_mv]⟩
    obtain ⟨h1, h2⟩ := zpow_mem hu (G.S.A ((G.π σ).symm i) ⬝ᵥ G.S.gen) _ (hoff _ hne)
    intro w'' hw''
    rw [Set.mem_singleton_iff] at hw''
    subst hw''
    rw [monoM_tw', mono_cw]
    have h3 := ord_mv σ (mv σ⁻¹ w'') ((u ^ (G.S.A ((G.π σ).symm i) ⬝ᵥ G.S.gen) : Lˣ) : L)
    have h4 := (dp_mv σ (mv σ⁻¹ w'') _ _).2 h2
    have h5 := ord_mv σ (mv σ⁻¹ w'') (N : L)
    rw [mv_inv_mv] at h3 h4 h5
    rw [map_natCast] at h5
    rw [map_sub, map_one] at h4
    exact ⟨h3.trans h1, h5 ▸ h4⟩

end Gal

end

end Shared.Tor
