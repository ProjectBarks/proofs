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

public import ThinPart.Shared.Tor.Open

@[expose] public section

set_option linter.all false

/-!
# Expansion of root groups and coroot translations

If the closure at `w` of a group `H` of automorphisms contains all automorphisms close to `1`
and `H` is normalized by a point of the torus at which every root has nonzero order, then the
closure contains all root groups and the image of every coroot.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith LieArith.RFr Shared.Torus NumberField

noncomputable section

/-! ### Exponentials -/

section Exp
variable {D : ℕ} {F : Type} [Field F] [CharZero F]

theorem nilExp_intertwine {g x y : Mat D F} (h : g * x = y * g) :
    g * nilExp x = nilExp y * g := by
  have hp : ∀ i : ℕ, g * x ^ i = y ^ i * g := fun i => SemiconjBy.pow_right h i
  simp only [nilExp, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hp]

theorem nilExp_sub_one (A : Mat D F) :
    nilExp A - 1 = ∑ i ∈ range D, (((i + 1).factorial : F)⁻¹) • A ^ (i + 1) := by
  rw [nilExp, sum_range_succ']; simp

theorem nilExp_three {x : Mat D F} (hx : IsNilpotent x) {v : Vec D F}
    (h : x *ᵥ (x *ᵥ (x *ᵥ v)) = 0) :
    nilExp x *ᵥ v = v + x *ᵥ v + (1 / 2 : F) • (x *ᵥ (x *ᵥ v)) := by
  have h3 : (x ^ 3) *ᵥ v = 0 := by
    rwa [pow_succ, pow_succ, pow_one, ← mulVec_mulVec, ← mulVec_mulVec]
  have hD : x ^ (3 + D) = 0 := pow_eq_zero_of_le (Nat.le_add_left D 3) (pow_card_eq_zero hx)
  rw [nilExp_eq hx, IsNilpotent.exp_eq_sum hD, sum_mulVec, sum_range_add,
    sum_eq_zero (s := range D), add_zero]
  · simp [sum_range_succ, pow_two, mulVec_mulVec, ← _root_.Rat.cast_smul_eq_qsmul F, smul_mulVec]
  · intro i _
    rw [smul_mulVec, add_comm 3 i, pow_add, ← mulVec_mulVec, h3, mulVec_zero, smul_zero]

end Exp

/-! ### The Weyl element of a triple -/

section Triple
variable {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F}

/-- Coordinates in the span of a triple. -/
def tri (x h f : Vec D F) (a b d : F) : Vec D F := a • x + b • h + d • f

variable {x h f : Vec D F}

theorem tri_add (a b d a' b' d' : F) :
    tri x h f a b d + tri x h f a' b' d' = tri x h f (a + a') (b + b') (d + d') := by
  simp only [tri]; module

theorem tri_smul (t a b d : F) : t • tri x h f a b d = tri x h f (t * a) (t * b) (t * d) := by
  simp only [tri]; module

theorem tri_zero : tri x h f 0 0 0 = 0 := by simp [tri]

theorem tri_h (b : F) : tri x h f 0 b 0 = b • h := by simp [tri]

variable (hc : IsSemisimple c) (hx : IsNilpotent (ad c x)) (hf : IsNilpotent (ad c f))
  (hxf : br c x f = h) (hhx : br c h x = (2 : F) • x) (hhf : br c h f = -((2 : F) • f))

include hc hx hxf hhx in
theorem ex_x_tri (a b d : F) :
    nilExp (ad c x) *ᵥ tri x h f a b d = tri x h f (a - 2 * b - d) (b + d) d := by
  have key : ∀ a b d, ad c x *ᵥ tri x h f a b d = tri x h f (-2 * b) d 0 := fun a b d => by
    rw [ad_mulVec]; simp only [tri, br_add_right, br_smul_right, hc.alt, hxf, br_swap hc x h, hhx]
    module
  rw [nilExp_three hx]
  · simp only [key, tri_smul, tri_add]
    congr 1 <;> ring
  · simp only [key]; rw [← tri_zero (x := x) (h := h) (f := f)]; congr 1 <;> ring

include hc hf hxf hhf in
theorem ex_f_tri (a b d : F) :
    nilExp (ad c (-f)) *ᵥ tri x h f a b d = tri x h f a (b + a) (d - 2 * b - a) := by
  have key : ∀ a b d, ad c (-f) *ᵥ tri x h f a b d = tri x h f 0 a (-2 * b) := fun a b d => by
    rw [ad_mulVec, br_neg_left]
    simp only [tri, br_add_right, br_smul_right, hc.alt, br_swap hc f x, hxf, br_swap hc f h, hhf]
    module
  rw [nilExp_three (by rw [show ad c (-f) = -ad c f from map_neg (adL c) f]; exact hf.neg)]
  · simp only [key, tri_smul, tri_add]
    congr 1 <;> ring
  · simp only [key]; rw [← tri_zero (x := x) (h := h) (f := f)]; congr 1 <;> ring

include hc hx hf hxf hhx hhf in
theorem weyl_h : (nilExp (ad c x) * nilExp (ad c (-f)) * nilExp (ad c x)) *ᵥ h = -h := by
  conv_lhs => arg 2; rw [← one_smul F h, ← tri_h (x := x) (f := f)]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ex_x_tri hc hx hxf hhx, ex_f_tri hc hf hxf hhf,
    ex_x_tri hc hx hxf hhx]
  simp only [tri]; module

end Triple

theorem nilExp_fix {D : ℕ} {F : Type} [Field F] [CharZero F] {A : Mat D F} {v : Vec D F} (h : A *ᵥ v = 0) :
    nilExp A *ᵥ v = v := by
  have : (nilExp A - 1) *ᵥ v = 0 := by
    rw [nilExp_sub_one, sum_mulVec]
    exact sum_eq_zero fun i _ => by rw [smul_mulVec, pow_succ, ← mulVec_mulVec, h]; simp
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this

/-! ### Root groups -/

/-- The point `u ^ v` of the torus. -/
def cw {r : ℕ} {G : Type} [CommGroup G] (u : G) (v : Fin r → ℤ) : Fin r → G := fun j => u ^ v j

theorem mono_cw {r : ℕ} {G : Type} [CommGroup G] (u : G) (v a : Fin r → ℤ) :
    mono (cw u v) a = u ^ (a ⬝ᵥ v) := by
  unfold mono cw dotProduct
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, ih, _root_.zpow_add, ← _root_.zpow_mul, mul_comm (v j)]

section Frame
variable {S : RSys} {D : ℕ} {L : Type} [Field L] [NumberField L] {c : Bracket D L}
  (R : RFr S c) (hc : IsSemisimple c)

include hc in
theorem nil_e (i : Fin S.m) : IsNilpotent (ad c (R.e i)) := by
  set H := R.cart (cst L (S.cor i))
  have hH : ∀ (a : S.Ix) (n : ℕ), br c H ((ad c (R.e i) ^ n) *ᵥ R.v a) =
      ((S.evI (S.cor i) a + 2 * n : ℤ) : L) • ((ad c (R.e i) ^ n) *ᵥ R.v a) := fun a n => by
    induction n with
    | zero =>
      rw [pow_zero, one_mulVec, ← ad_mulVec, R.ad_cart, DBas.dg_v, S.evI_cast]; simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ad_mulVec, hc.jacobi, ih, br_smul_right, R.br_cart_e,
        ev_cst, S.ev_cor, br_smul_left, ← add_smul]
      congr 1; push_cast; ring
  have hwt : ∀ (a : S.Ix) (n : ℕ) (b : S.Ix),
      R.co b ((ad c (R.e i) ^ n) *ᵥ R.v a) ≠ 0 →
        S.evI (S.cor i) b = S.evI (S.cor i) a + 2 * n := fun a n b hb => by
    have := R.co_br_cart (cst L (S.cor i)) ((ad c (R.e i) ^ n) *ᵥ R.v a) b
    rw [hH, map_smul, smul_eq_mul, S.evI_cast] at this
    exact_mod_cast (mul_right_cancel₀ hb this).symm
  set B : ℤ := ∑ l, |pr S l i|
  have hB : ∀ a : S.Ix, |S.evI (S.cor i) a| ≤ B := fun a => by
    rcases a with a | l
    · simp only [RSys.evI, abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
    · exact single_le_sum (f := fun l => |pr S l i|) (fun _ _ => abs_nonneg _) (mem_univ l)
  refine ⟨B.toNat + 1, R.mat_ext fun a => R.toDBas.ext fun b => ?_⟩
  rw [zero_mulVec, map_zero]
  by_contra hb
  have := hwt a _ b hb
  have := abs_le.1 (hB a); have := abs_le.1 (hB b)
  omega

include hc in
theorem nil_xe (i : Fin S.m) (t : L) : IsNilpotent (ad c (t • R.e i)) := by
  rw [ad_smul]; exact isNilpotent_smul' (nil_e R hc i) t

/-- The root group. -/
def xe (i : Fin S.m) (t : L) : (Mat D L)ˣ := expU (nil_xe R hc i t)

theorem coe_xe (i : Fin S.m) (t : L) : (xe R hc i t : Mat D L) = nilExp (ad c (t • R.e i)) :=
  (nilExp_eq (nil_xe R hc i t)).symm

theorem xe_mem (i : Fin S.m) (t : L) : xe R hc i t ∈ autGroup c :=
  preserves_exp hc (nil_xe R hc i t)

theorem T_xe (z : Fin S.r → Lˣ) (i : Fin S.m) (t : L) :
    R.T z * xe R hc i t * (R.T z)⁻¹ = xe R hc i (((mono z (S.A i) : Lˣ) : L) * t) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_xe, coe_xe]
  refine nilExp_intertwine ?_
  rw [mul_ad_of_preserves (R.T_mem hc z), mulVec_smul, T_e, smul_smul, mul_comm]

/-- The Weyl element of a root. -/
def wy (i : Fin S.m) : (Mat D L)ˣ := xe R hc i 1 * xe R hc (S.neg i) (-1) * xe R hc i 1

theorem wy_mem (i : Fin S.m) : wy R hc i ∈ autGroup c :=
  mul_mem (mul_mem (xe_mem R hc _ _) (xe_mem R hc _ _)) (xe_mem R hc _ _)

theorem coe_wy (i : Fin S.m) : (wy R hc i : Mat D L) =
    nilExp (ad c (R.e i)) * nilExp (ad c (-R.e (S.neg i))) * nilExp (ad c (R.e i)) := by
  simp only [wy, Units.val_mul, coe_xe, one_smul, neg_smul]

theorem cart_sub' (t t' : Fin S.r → L) : R.cart (t - t') = R.cart t - R.cart t' := by
  rw [eq_sub_iff_add_eq, ← R.cart_add, sub_add_cancel]

/-- The reflection in a simple root. -/
def rf (S : RSys) (j : Fin S.r) (u : Fin S.r → L) : Fin S.r → L :=
  u - u j • cst L (S.cor (S.s j))

theorem rf_rf (j : Fin S.r) (u : Fin S.r → L) : rf S j (rf S j u) = u := by
  have h2 : (S.cor (S.s j) j : L) = 2 := by
    have := S.ev_cor (S.s j); rw [S.ev_s] at this; rw [this]; simp
  funext l
  simp only [rf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst, h2]; ring

theorem wy_cart (j : Fin S.r) (u : Fin S.r → L) :
    (wy R hc (S.s j) : Mat D L) *ᵥ R.cart u = R.cart (rf S j u) := by
  set i := S.s j
  set H := R.cart (cst L (S.cor i))
  set u0 := u - (u j / 2) • cst L (S.cor i)
  have h2 : S.ev (cst L (S.cor i)) i = 2 := by rw [ev_cst, S.ev_cor]; simp
  have hu0 : S.ev u0 i = 0 := by
    have : S.ev u0 i = S.ev u i - u j / 2 * S.ev (cst L (S.cor i)) i := by
      rw [← ev_smul']; exact congrFun (mulVec_sub _ _ _) i
    rw [this, h2, S.ev_s]; ring
  have hfix : (wy R hc i : Mat D L) *ᵥ R.cart u0 = R.cart u0 := by
    have a1 : ad c (R.e i) *ᵥ R.cart u0 = 0 := by
      rw [ad_mulVec, br_swap hc, R.br_cart_e, hu0]; simp
    have a2 : ad c (-R.e (S.neg i)) *ᵥ R.cart u0 = 0 := by
      rw [ad_mulVec, br_neg_left, br_swap hc, R.br_cart_e, S.ev_neg, hu0]; simp
    rw [coe_wy, ← mulVec_mulVec, ← mulVec_mulVec, nilExp_fix a1, nilExp_fix a2, nilExp_fix a1]
  have hneg : (wy R hc i : Mat D L) *ᵥ H = -H := by
    rw [coe_wy]
    refine weyl_h hc (nil_e R hc i) (nil_e R hc _) (R.br_opp i) ?_ ?_
    · rw [R.br_cart_e, h2]
    · rw [R.br_cart_e, S.ev_neg, h2, neg_smul]
  have hu : R.cart u = R.cart u0 + (u j / 2) • H := by
    rw [← R.cart_smul, ← R.cart_add, sub_add_cancel]
  rw [hu, mulVec_add, mulVec_smul, hfix, hneg, smul_neg, ← R.cart_smul, ← sub_eq_add_neg,
    ← cart_sub']
  congr 1; funext l
  simp only [u0, rf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, i]; ring

/-- The Weyl element as a transport. -/
def wyTr (j : Fin S.r) : Tr R R where
  σ := RingHom.id L
  f := (toLin' (wy R hc (S.s j) : Mat D L)).toAddMonoidHom
  smul r x := mulVec_smul (wy R hc (S.s j) : Mat D L) r x
  br := wy_mem R hc _
  inj x y h := by
    have := congrArg ((((wy R hc (S.s j))⁻¹ : (Mat D L)ˣ) : Mat D L) *ᵥ ·) h
    change _ *ᵥ ((wy R hc (S.s j) : Mat D L) *ᵥ x) =
      _ *ᵥ ((wy R hc (S.s j) : Mat D L) *ᵥ y) at this
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using this
  cart l := ⟨rf S j (Pi.single l 1), by rw [← R.cart_single]; exact wy_cart R hc j _⟩
  cart' l := ⟨rf S j (Pi.single l 1), by
    rw [← R.cart_single]; exact (wy_cart R hc j _).trans (by rw [rf_rf])⟩

/-- Coroot translations are products of elements of root groups. -/
theorem cor_mem {K : Subgroup (Mat D L)ˣ} (j : Fin S.r)
    (hK : ∀ t, xe R hc (S.s j) t ∈ K) (hK' : ∀ t, xe R hc (S.neg (S.s j)) t ∈ K) (u : Lˣ) :
    R.T (cw u (S.cor (S.s j))) ∈ K := by
  classical
  set n := wy R hc (S.s j)
  set τ := wyTr R hc j
  let t : Fin S.r → Lˣ := Pi.mulSingle j u
  have hn : n ∈ K := mul_mem (mul_mem (hK _) (hK' _)) (hK _)
  have hcj : ∀ i, (∀ t', xe R hc i t' ∈ K) → ∀ t', R.T t * xe R hc i t' * (R.T t)⁻¹ ∈ K :=
    fun i h t' => by rw [T_xe]; exact h _
  let t' : Fin S.r → Lˣ := fun l => monoM S.A t (τ.perm.symm (S.s l))
  have h1 : n * (R.T t)⁻¹ = (R.T t')⁻¹ * n := by
    rw [← map_inv, ← map_inv]
    refine Units.ext (R.mat_ext fun a => ?_)
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    have := τ.map_T hc hc t⁻¹ (R.v a)
    have e : (fun l => Units.map (τ.σ : L →* L) (monoM S.A t⁻¹ (τ.perm.symm (S.s l)))) = t'⁻¹ :=
      funext fun l => Units.ext (by simp [t', monoM, τ, wyTr])
    rwa [e] at this
  have hact : RSys.act τ.perm (Pi.single j 1 : Fin S.r → L) = rf S j (Pi.single j 1) :=
    R.cart_injective ((τ.map_cart_eq hc hc _).symm.trans (wy_cart R hc j _))
  have h2 : t * t'⁻¹ = cw u (S.cor (S.s j)) := funext fun l => by
    have h3 := (τ.isAut hc hc).ev_act' (Pi.single j 1 : Fin S.r → L) (S.s l)
    have hev : ∀ i, S.ev (Pi.single j 1 : Fin S.r → L) i = (S.A i j : L) := fun i => by
      simp [RSys.ev_apply, Pi.single_apply]
    rw [hact, hev, rf] at h3
    have h4 : S.ev ((Pi.single j 1 : Fin S.r → L) - (Pi.single j 1 : Fin S.r → L) j •
        cst L (S.cor (S.s j))) (S.s l) = (S.A (S.s l) j : L) - S.cor (S.s j) l := by
      rw [S.ev_s, ← hev, S.ev_s]; simp
    rw [h4] at h3
    have h5 : S.A (τ.perm.symm (S.s l)) j = S.A (S.s l) j - S.cor (S.s j) l := by
      exact_mod_cast h3.symm
    have hm : ∀ a : Fin S.r → ℤ, mono t a = u ^ a j := fun a => by
      rw [mono, prod_eq_single j (fun b _ hb => by simp [t, hb]) (by simp)]; simp [t]
    have h6 : t l = u ^ S.A (S.s l) j := by rw [← hm, S.A_s]; simp
    change t l * (mono t _)⁻¹ = u ^ _
    rw [hm, h5, h6, ← _root_.zpow_sub]; congr 1; ring
  have h7 : R.T t * n * (R.T t)⁻¹ * n⁻¹ = R.T (cw u (S.cor (S.s j))) := by
    rw [mul_assoc (R.T t), h1, ← h2, map_mul, map_inv]; group
  rw [← h7]
  refine mul_mem ?_ (inv_mem hn)
  rw [show R.T t * n * (R.T t)⁻¹ = (R.T t * xe R hc (S.s j) 1 * (R.T t)⁻¹) *
    (R.T t * xe R hc (S.neg (S.s j)) (-1) * (R.T t)⁻¹) *
    (R.T t * xe R hc (S.s j) 1 * (R.T t)⁻¹) by simp only [n, wy]; group]
  exact mul_mem (mul_mem (hcj _ hK _) (hcj _ hK' _)) (hcj _ hK _)

/-- Every point of the image of the coroot lattice. -/
theorem cw_mem {K : Subgroup (Mat D L)ˣ}
    (hK : ∀ j u, R.T (cw u (S.cor (S.s j))) ∈ K) (u : Lˣ) {v : Fin S.r → ℤ} (hv : S.InQ v) :
    R.T (cw u v) ∈ K := by
  obtain ⟨w, rfl⟩ := hv
  let N : AddSubgroup (Fin S.r → ℤ) :=
    { carrier := {v | R.T (cw u v) ∈ K}
      zero_mem' := by
        change R.T (cw u 0) ∈ K
        rw [show cw u (0 : Fin S.r → ℤ) = 1 from funext fun _ => zpow_zero u, map_one]
        exact one_mem _
      add_mem' := fun {a b} ha hb => by
        change R.T (cw u (a + b)) ∈ K
        rw [show cw u (a + b) = cw u a * cw u b from funext fun _ => _root_.zpow_add u _ _,
          map_mul]
        exact mul_mem ha hb
      neg_mem' := fun {a} ha => by
        change R.T (cw u (-a)) ∈ K
        rw [show cw u (-a) = (cw u a)⁻¹ from funext fun _ => _root_.zpow_neg u _, map_inv]
        exact inv_mem ha }
  change _ ∈ N
  rw [show S.C *ᵥ w = ∑ j, w j • S.cor (S.s j) by
    funext l; simp [mulVec, dotProduct, S.cor_s, Finset.sum_apply, mul_comm]]
  exact sum_mem fun j _ => zsmul_mem (show S.cor (S.s j) ∈ N from hK j u) _

/-! ### Expansion -/

theorem exists_dp_xe (w : Pm L) (i : Fin S.m) (m : ℤ) :
    ∃ K : ℤ, ∀ t : L, Dp w K t → Cg w m (xe R hc i t) := by
  obtain ⟨l, hl⟩ := exists_dm w (ad c (R.e i))
  obtain ⟨l', hl'⟩ := exists_dv w fun n : Fin D => (((n + 1 : ℕ).factorial : L)⁻¹)
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℤ, 0 ≤ q ∧ m ≤ l' + q := ⟨max 0 (m - l'), by omega, by omega⟩
  refine ⟨q - l, fun t ht => ?_⟩
  have hA : Dm w q (ad c (t • R.e i)) := by
    rw [ad_smul]; exact Dm.smul' ht hl (by omega)
  have hp : ∀ n : ℕ, Dm w q (ad c (t • R.e i) ^ (n + 1)) := fun n => by
    induction n with
    | zero => rwa [zero_add, pow_one]
    | succ n ih => rw [pow_succ]; exact ih.mul' hA (by omega)
  unfold Cg
  rw [coe_xe, nilExp_sub_one]
  exact dm_sum _ fun n hn => Dm.smul' (hl' ⟨n, mem_range.1 hn⟩) (hp n) (by omega)

/-- **Expansion.** -/
theorem xe_mem_clo {w : Pm L} {H : Subgroup (Mat D L)ˣ} {m : ℤ}
    (ho : ∀ g ∈ autGroup c, Cg w m g → g ∈ clo w H) {s : Fin S.r → Lˣ}
    (hs : ∀ h ∈ H, R.T s * h * (R.T s)⁻¹ ∈ H) (hs' : ∀ h ∈ H, (R.T s)⁻¹ * h * R.T s ∈ H)
    (i : Fin S.m) (hi : S.ev (dvOf s w) i ≠ 0) (t : L) : xe R hc i t ∈ clo w H := by
  obtain ⟨K, hK⟩ := exists_dp_xe R hc w i m
  have hN : R.T s ∈ Subgroup.normalizer (clo w H : Set (Mat D L)ˣ) := fun g => by
    refine ⟨conj_mem_clo hs, fun h => ?_⟩
    have := conj_mem_clo (s := (R.T s)⁻¹) (by simpa using hs') h
    rwa [show (R.T s)⁻¹ * (R.T s * g * (R.T s)⁻¹) * (R.T s)⁻¹⁻¹ = g by group] at this
  rw [ev_dvOf] at hi
  obtain ⟨N, hN1⟩ : ∃ N : ℤ, K - ord w t ≤ N * ou w (mono s (S.A i)) := by
    set e := ou w (mono s (S.A i))
    have h1 : 1 ≤ e * e := (mul_self_pos.2 hi)
    refine ⟨e * max 0 (K - ord w t), ?_⟩
    have h2 := le_mul_of_one_le_left (le_max_left 0 (K - ord w t)) h1
    have h3 := le_max_right 0 (K - ord w t)
    linarith
  have h1 : xe R hc i (((mono (s ^ N) (S.A i) : Lˣ) : L) * t) ∈ clo w H := by
    refine ho _ (xe_mem R hc _ _) (hK _ ?_)
    rw [dp_mul_iff (Units.ne_zero _)]
    refine (dp_self w t).mono ?_
    change K - ou w _ ≤ _
    rw [mono_zpow, ou_zpow]; omega
  have h2 := (Subgroup.mem_normalizer_iff.1 (zpow_mem hN (-N)) _).1 h1
  rwa [← map_zpow, T_xe, ← mul_assoc, ← Units.val_mul, ← mono_mul, ← _root_.zpow_add,
    neg_add_cancel, zpow_zero, mono_one, Units.val_one, one_mul] at h2

end Frame

end

end Shared.Tor
