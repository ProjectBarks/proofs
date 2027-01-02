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

public import ThinPart.LieArith.Reg

@[expose] public section

set_option linter.all false

/-!
# Symmetry of closed sets of roots

Let `Ψ` be a closed set of roots, stable under a family of transports of a root frame that
fix no nonzero coweight. Then `Ψ = -Ψ`, and the Killing form is nondegenerate on every
subalgebra containing the Cartan subalgebra whose roots form such a set.
-/

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tor

open Module Finset Matrix ThinPart LieArith LieArith.RFr

noncomputable section

/-! ### Interpolation -/

/-- A function of `d` is a combination of the first powers of `d`. -/
theorem mem_span_pow {ι F : Type} [Fintype ι] [Field F] (d d' : ι → F)
    (h : ∀ a b, d a = d b → d' a = d' b) :
    d' ∈ Submodule.span F (Set.range fun j : Fin (Fintype.card ι) => d ^ (j : ℕ)) := by
  classical
  let s := univ.image d
  let r : F → F := fun x => if hx : ∃ a, d a = x then d' hx.choose else 0
  let p := Lagrange.interpolate s id r
  have hp : ∀ x, p.eval x = ∑ j ∈ range (Fintype.card ι), p.coeff j * x ^ j := fun x => by
    by_cases h0 : p = 0
    · simp [h0]
    have h1 : p.degree < s.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
    exact Polynomial.eval_eq_sum_range'
      (((Polynomial.natDegree_lt_iff_degree_lt h0).2 h1).trans_le card_image_le) _
  have : d' = ∑ j : Fin (Fintype.card ι), p.coeff j • d ^ (j : ℕ) := by
    ext a
    have ha : ∃ b, d b = d a := ⟨a, rfl⟩
    have e : p.eval (d a) = r (d a) :=
      Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (mem_image_of_mem d (mem_univ a))
    have e' : r (d a) = d' a := by simp only [r, dif_pos ha]; exact h _ _ ha.choose_spec
    rw [← e', ← e, hp, ← Fin.sum_univ_eq_sum_range fun j => p.coeff j * d a ^ j]
    simp
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

section Dg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {F : Type} [Field F] (B : DBas ι D F)

/-- `dg` as a linear map. -/
def dgL : (ι → F) →ₗ[F] Mat D F where
  toFun := B.dg
  map_add' d d' := (B.dg_add d d').symm
  map_smul' r d := (B.dg_smul r d).symm

theorem dg_mem_span {d d' : ι → F} (h : ∀ a b, d a = d b → d' a = d' b) :
    B.dg d' ∈ Submodule.span F (Set.range fun j : Fin (Fintype.card ι) => B.dg d ^ (j : ℕ)) := by
  have := Submodule.mem_map_of_mem (f := dgL B) (mem_span_pow d d' h)
  rw [Submodule.map_span, ← Set.range_comp] at this
  simpa [Function.comp_def, dgL, B.dg_pow] using this

end Dg

/-! ### An `sl₂` lemma -/

section Sl2

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The relations of `sl₂` on a space whose weights are bounded below. -/
structure Sl2 (E F H : V →ₗ[K] V) (lo : ℤ) : Prop where
  ef : ∀ x, E (F x) = F (E x) + H x
  he : ∀ x, H (E x) = E (H x) + (2 : K) • E x
  hf : ∀ x, H (F x) = F (H x) - (2 : K) • F x
  low : ∀ (x : V) (μ : ℤ), H x = (μ : K) • x → μ < lo → x = 0

variable {E F H : V →ₗ[K] V} {lo : ℤ}

theorem pow_succ_app (E : V →ₗ[K] V) (j : ℕ) (x : V) : (E ^ (j + 1)) x = E ((E ^ j) x) := by
  rw [pow_succ']; rfl

theorem Sl2.wt (s : Sl2 E F H lo) {x : V} {μ : ℤ} (hx : H x = (μ : K) • x) (j : ℕ) :
    H ((E ^ j) x) = ((μ + 2 * j : ℤ) : K) • (E ^ j) x := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [pow_succ_app, s.he, ih, map_smul, ← add_smul]
    congr 1; push_cast; ring

theorem Sl2.comm (s : Sl2 E F H lo) {x : V} {μ : ℤ} (hx : H x = (μ : K) • x) (j : ℕ) :
    (E ^ (j + 1)) (F x) = F ((E ^ (j + 1)) x) + (((j + 1) * (μ + j) : ℤ) : K) • (E ^ j) x := by
  induction j with
  | zero => simpa [hx] using s.ef x
  | succ j ih =>
    rw [pow_succ_app E (j + 1), pow_succ_app E (j + 1), ih, map_add, s.ef, map_smul, s.wt hx,
      ← pow_succ_app, ← pow_succ_app, add_assoc, ← add_smul]
    congr 2; push_cast; ring

/-- `E ^ k` is injective on vectors of weight at most `-k`. -/
theorem Sl2.eq_zero (s : Sl2 E F H lo) (n : ℕ) : ∀ {x : V} {μ : ℤ} (k : ℕ),
    H x = (μ : K) • x → μ < lo + n → (E ^ k) x = 0 → μ + k ≤ 0 → x = 0 := by
  induction n with
  | zero => intro x μ k hx hn _ _; exact s.low x μ hx (by simpa using hn)
  | succ n ih =>
    intro x μ k hx hn hE hk
    rcases k with _ | k
    · simpa using hE
    have hE' : (E ^ (k + 1 + 1)) x = 0 := by rw [pow_succ_app, hE, map_zero]
    have hF : F x = 0 := ih (k + 2) (μ := μ - 2)
      (by rw [s.hf, hx, map_smul, ← sub_smul]; congr 1; push_cast; ring) (by push_cast at hn; omega)
      (by rw [s.comm hx, hE', hE]; simp) (by omega)
    clear hE'
    induction k with
    | zero =>
      have := s.comm hx 0
      rw [hF, map_zero, hE, map_zero, zero_add] at this
      refine (smul_eq_zero.1 this.symm).resolve_left ?_
      exact_mod_cast (by omega : ((0 + 1) * (μ + 0) : ℤ) ≠ 0)
    | succ k ih =>
      have := s.comm hx (k + 1)
      rw [hF, map_zero, hE, map_zero, zero_add] at this
      refine ih ((smul_eq_zero.1 this.symm).resolve_left ?_) (by omega)
      have : ((k + 1 + 1) * (μ + (k + 1)) : ℤ) ≠ 0 := mul_ne_zero (by omega) (by omega)
      exact_mod_cast this

end Sl2

/-! ### Frames -/

/-- The pairing `⟨l, i^∨⟩`. -/
abbrev pr (S : RSys) (l i : Fin S.m) : ℤ := S.ev (S.cor i) l

theorem pr_self (S : RSys) (i : Fin S.m) : pr S i i = 2 := S.two i

/-- Integer coweights in a field. -/
abbrev cst {r : ℕ} (F : Type) [CommRing F] (w : Fin r → ℤ) : Fin r → F := fun j => w j

theorem ev_cst {S : RSys} {F : Type} [CommRing F] (w : Fin S.r → ℤ) (i : Fin S.m) :
    S.ev (cst F w) i = (S.ev w i : ℤ) := S.evI_cast w (.inr i)

theorem ev_add' {S : RSys} {F : Type} [CommRing F] (w w' : Fin S.r → F) (i : Fin S.m) :
    S.ev (w + w') i = S.ev w i + S.ev w' i := congrFun (mulVec_add _ _ _) i

theorem ev_smul' {S : RSys} {F : Type} [CommRing F] (r : F) (w : Fin S.r → F) (i : Fin S.m) :
    S.ev (r • w) i = r * S.ev w i := congrFun (mulVec_smul _ _ _) i

theorem ev_sum' {S : RSys} {F ι : Type} [CommRing F] (s : Finset ι) (w : ι → Fin S.r → F)
    (i : Fin S.m) : S.ev (∑ l ∈ s, w l) i = ∑ l ∈ s, S.ev (w l) i := by
  simp [RSys.ev_apply, Finset.sum_apply, mul_sum]; exact sum_comm

section Frame
variable {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} (R : RFr S c)
  (hc : IsSemisimple c)
include hc

theorem kil_v_eq_zero {a b : S.Ix} (h : S.wt a + S.wt b ≠ 0) : killing c (R.v a) (R.v b) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have h1 := killing_br hc (R.v a) (R.h j) (R.v b)
  rw [br_swap hc (R.v a), R.br_h_v, R.br_h_v, ← kilL_apply, ← kilL_apply, map_neg, map_smul,
    map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  refine (mul_eq_zero.1 (?_ : ((S.wt a + S.wt b) j : F) * _ = 0)).resolve_left
    (Int.cast_ne_zero.2 hj)
  rw [Pi.add_apply, Int.cast_add]; simp only [kilL_apply] at h1; linear_combination -h1

theorem kil_e (x : Vec D F) (i : Fin S.m) :
    killing c x (R.e (S.neg i)) = R.co (.inr i) x * killing c (R.e i) (R.e (S.neg i)) := by
  conv_lhs => rw [← R.sum_co x]
  rw [← kilL_apply, map_sum, LinearMap.sum_apply, sum_eq_single (.inr i)]
  · simp
  · intro a _ ha
    rw [map_smul, LinearMap.smul_apply, kilL_apply, kil_v_eq_zero R hc, smul_zero]
    intro e
    have e' : S.wt a = S.A i := by
      rw [eq_neg_of_add_eq_zero_left e]; simp [RSys.wt, S.A_neg]
    rcases a with a | a
    · exact S.ne i e'.symm
    · exact ha (by rw [S.inj e'])
  · simp

theorem kil_cart_e (t : Fin S.r → F) (i : Fin S.m) : killing c (R.cart t) (R.e i) = 0 := by
  rw [← kilL_apply, cart, map_sum, LinearMap.sum_apply]
  exact sum_eq_zero fun j _ => by
    rw [map_smul, LinearMap.smul_apply, kilL_apply,
      kil_v_eq_zero R hc (by simpa [RSys.wt] using S.ne i), smul_zero]

theorem cart_eq_zero {t : Fin S.r → F} (h : ∀ t', killing c (R.cart t) (R.cart t') = 0) :
    t = 0 := R.cart_injective (by
  rw [show R.cart 0 = 0 by simp [cart]]
  refine eq_zero_of_killing hc fun y => ?_
  rw [← R.sum_co y, ← kilL_apply, map_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [map_smul, kilL_apply]
  rcases a with j | i
  · rw [show R.v (.inl j) = R.cart (Pi.single j 1) from (R.cart_single j).symm, h, smul_zero]
  · rw [kil_cart_e R hc, smul_zero])

theorem kil_opp_ne_zero (i : Fin S.m) : killing c (R.e i) (R.e (S.neg i)) ≠ 0 := fun h0 => by
  have : cst F (S.cor i) = 0 := cart_eq_zero R hc fun t => by
    rw [killing_comm, ← R.br_opp, ← killing_br hc, R.br_cart_e, ← kilL_apply, map_smul,
      LinearMap.smul_apply, kilL_apply, h0, smul_zero]
  have h2 := ev_cst (F := F) (S.cor i) i
  rw [this, S.ev_cor] at h2
  simp [RSys.ev_apply] at h2

/-- The `sl₂` triple of a root. -/
theorem sl2 (b : Fin S.m) : Sl2 (brL c (R.e b)) (brL c (R.e (S.neg b)))
    (brL c (R.cart (cst F (S.cor b)))) (-∑ i, |pr S i b|) where
  ef x := by
    simp only [brL_apply]; rw [hc.jacobi, R.br_opp, add_comm]
  he x := by
    simp only [brL_apply]; rw [hc.jacobi, R.br_cart_e, ev_cst, S.ev_cor, br_smul_left, add_comm]
    simp
  hf x := by
    simp only [brL_apply]
    rw [hc.jacobi, R.br_cart_e, S.ev_neg, ev_cst, S.ev_cor, br_smul_left, sub_eq_add_neg,
      add_comm]
    simp
  low x μ hx hμ := R.toDBas.ext fun a => by
    rw [map_zero]
    by_contra h0
    have h1 := R.co_br_cart (cst F (S.cor b)) x a
    rw [brL_apply] at hx
    rw [hx, map_smul, smul_eq_mul, S.evI_cast] at h1
    have h2 : μ = S.evI (S.cor b) a := by exact_mod_cast mul_right_cancel₀ h0 h1
    have h3 : 0 ≤ ∑ i, |pr S i b| := sum_nonneg fun _ _ => abs_nonneg _
    rcases a with a | i
    · simp [RSys.evI] at h2; omega
    · have := single_le_sum (f := fun i => |pr S i b|) (fun _ _ => abs_nonneg _)
        (mem_univ i)
      have := neg_abs_le (pr S i b)
      change μ = pr S i b at h2; omega

end Frame

/-- Transports preserve coroots. -/
theorem cor_perm {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F}
    {R : RFr S c} (hc : IsSemisimple c) (τ : Tr R R) (i l : Fin S.m) :
    pr S (τ.perm l) (τ.perm i) = pr S l i := by
  obtain ⟨u, hu, e⟩ := τ.rt_spec i
  obtain ⟨u', hu', e'⟩ := τ.rt_spec (S.neg i)
  have h1 := τ.br (R.e i) (R.e (S.neg i))
  rw [R.br_opp, τ.map_cart_eq hc hc, e, e', τ.perm_neg hc, br_smul_left, br_smul_right,
    R.br_opp, smul_smul, ← R.cart_smul] at h1
  have h2 : ∀ l, (pr S l i : F) = u * u' * (pr S (τ.perm l) (τ.perm i) : ℤ) :=
    fun l => by
      have := congrArg (fun t => S.ev t (τ.perm l)) (R.cart_injective h1)
      simp only [(τ.isAut hc hc).ev_act, map_intCast, ev_smul'] at this
      rw [← ev_cst, ← ev_cst]; exact this
  have h3 := h2 i
  rw [pr_self, pr_self] at h3
  have h4 : (pr S (τ.perm l) (τ.perm i) : F) = (pr S l i : ℤ) := by
    rw [h2]; push_cast at h3
    linear_combination (pr S (τ.perm l) (τ.perm i) : F) * h3 / 2
  exact_mod_cast h4

section Sub
variable {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} (R : RFr S c)
  (hc : IsSemisimple c)

/-- A subalgebra containing the Cartan subalgebra. -/
structure Sub (W : Submodule F (Vec D F)) : Prop where
  cart : ∀ t, R.cart t ∈ W
  br : ∀ x ∈ W, ∀ y ∈ W, ThinPart.br c x y ∈ W

variable {R} {W : Submodule F (Vec D F)}

theorem Sub.comp (hW : Sub R W) {x : Vec D F} (hx : x ∈ W) {i : Fin S.m}
    (hi : R.co (.inr i) x ≠ 0) : R.e i ∈ W := by
  let d := S.evI (cst F S.gen)
  have hmem : R.dg (Pi.single (.inr i) 1) ∈ Submodule.span F
      (Set.range fun j : Fin (Fintype.card S.Ix) => R.dg d ^ (j : ℕ)) :=
    dg_mem_span _ fun a b e => by
      simp only [d, S.evI_cast, S.evI_eq, Int.cast_inj] at e
      have := S.ev_gen_inj e
      by_cases ha : a = .inr i
      · subst ha; rcases b with b | b <;> simp_all [RSys.cls]
      · have hb : b ≠ .inr i := by rintro rfl; rcases a with a | a <;> simp_all [RSys.cls]
        simp [ha, hb]
  have hpow : ∀ j : ℕ, (R.dg d ^ j) *ᵥ x ∈ W := fun j => by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [pow_succ', ← mulVec_mulVec]
      have := hW.br _ (hW.cart (cst F S.gen)) _ ih
      rwa [← ad_mulVec, R.ad_cart] at this
  have key : ∀ M ∈ Submodule.span F
      (Set.range fun j : Fin (Fintype.card S.Ix) => R.dg d ^ (j : ℕ)), M *ᵥ x ∈ W := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem M hM => obtain ⟨j, rfl⟩ := hM; exact hpow j
    | zero => simp
    | add M N _ _ h1 h2 => rw [add_mulVec]; exact add_mem h1 h2
    | smul r M _ h => rw [smul_mulVec]; exact W.smul_mem r h
  have := W.smul_mem (R.co (.inr i) x)⁻¹ (key _ hmem)
  rwa [R.dg_mulVec, sum_eq_single (.inr i) (fun a _ ha => by simp [ha]) (by simp),
    Pi.single_eq_same, one_mul, smul_smul, inv_mul_cancel₀ hi, one_smul] at this

include hc

theorem Sub.add (hW : Sub R W) {i j l : Fin S.m} (e : S.A l = S.A i + S.A j) (hi : R.e i ∈ W)
    (hj : R.e j ∈ W) : R.e l ∈ W := by
  obtain ⟨u, hu, e'⟩ := R.br_e_e hc e
  exact hW.comp (hW.br _ hi _ hj) (by simpa [e'] using hu)

/-- Moving up along the root `b` inside `W`. -/
theorem Sub.up (hW : Sub R W) {b i : Fin S.m} (hb : R.e b ∈ W) (hi : R.e i ∈ W)
    (hneg : pr S i b < 0) (hni : R.e (S.neg i) ∉ W) :
    ∃ l, S.A l = S.A i + (-pr S i b) • S.A b ∧ R.e l ∈ W ∧ R.e (S.neg l) ∉ W := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hneg.le)
  have hwt : brL c (R.cart (cst F (S.cor b))) (R.e i) = (pr S i b : F) • R.e i := by
    rw [brL_apply, R.br_cart_e, ev_cst]
  have hne : ((brL c (R.e b)) ^ k) (R.e i) ≠ 0 := fun h0 => R.e_ne_zero i
    ((sl2 R hc b).eq_zero (pr S i b + ∑ i, |pr S i b| + 1).toNat k hwt
      (by have := Int.self_le_toNat (pr S i b + ∑ i, |pr S i b| + 1); omega) h0 (by omega))
  have step : ∀ k : ℕ, ((brL c (R.e b)) ^ k) (R.e i) = 0 ∨ ∃ (l : Fin S.m) (u : F),
      ((brL c (R.e b)) ^ k) (R.e i) = u • R.e l ∧ S.A l = S.A i + (k : ℤ) • S.A b ∧
        R.e l ∈ W ∧ R.e (S.neg l) ∉ W := by
    intro k
    induction k with
    | zero => exact .inr ⟨i, 1, by simp, by simp, hi, hni⟩
    | succ k ih =>
      rw [pow_succ_app, brL_apply]
      rcases ih with h | ⟨l, u, e, hl, hl1, hl2⟩
      · simp [h]
      rw [e, br_smul_right]
      have hne' : l ≠ S.neg b := by rintro rfl; exact hl2 (by rwa [S.neg_neg])
      by_cases h : ∃ l', S.A l' = S.A b + S.A l
      · obtain ⟨l', hl'⟩ := h
        obtain ⟨u', -, e'⟩ := R.br_e_e hc hl'
        refine .inr ⟨l', u * u', by rw [e', smul_smul], ?_, hW.add hc hl' hb hl1, fun h' => hl2 ?_⟩
        · rw [hl', hl]; push_cast; rw [add_smul, one_smul]; abel
        · exact hW.add hc (by rw [S.A_neg, S.A_neg, hl']; abel) h' hb
      · left; rw [R.br_e_e_eq_zero hc hne' (not_exists.1 h), smul_zero]
  obtain ⟨l, -, -, hl⟩ := (step k).resolve_left hne
  exact ⟨l, hk ▸ hl⟩

end Sub

theorem dot_shift {r : ℕ} (a b w : Fin r → ℤ) (k : ℤ) : (a + k • b) ⬝ᵥ w = a ⬝ᵥ w + k * (b ⬝ᵥ w) := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem pr_shift {S : RSys} {i b l : Fin S.m} {k : ℤ} (e : S.A l = S.A i + k • S.A b) :
    pr S l b = pr S i b + 2 * k := by
  change S.A l ⬝ᵥ S.cor b = S.A i ⬝ᵥ S.cor b + _
  rw [e, dot_shift, show S.A b ⬝ᵥ S.cor b = 2 from S.two b, mul_comm]

/-- If every negative value is matched by its opposite, the sum is positive. -/
theorem sum_pos_of_match {ι : Type} [DecidableEq ι] (U : Finset ι) (μ : ι → ℤ) (f : ι → ι)
    (hf : ∀ i ∈ U, μ i < 0 → f i ∈ U ∧ μ (f i) = -μ i)
    (hinj : ∀ i ∈ U, ∀ j ∈ U, μ i < 0 → μ j < 0 → f i = f j → i = j)
    {b : ι} (hb : b ∈ U) (hμ : 0 < μ b) (hnb : ∀ i ∈ U, μ i < 0 → f i ≠ b) :
    0 < ∑ i ∈ U, μ i := by
  let N := U.filter fun i => μ i < 0
  have hN : ∀ i, i ∈ N ↔ i ∈ U ∧ μ i < 0 := fun i => mem_filter
  have hdis : Disjoint N (N.image f) := disjoint_left.2 fun i hi hi' => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi'
    have := hf j ((hN j).1 hj).1 ((hN j).1 hj).2
    have := (hN _).1 hi; have := (hN j).1 hj; omega
  have hsub : N ∪ N.image f ⊆ U := union_subset (filter_subset _ _) fun i hi => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi; exact (hf j ((hN j).1 hj).1 ((hN j).1 hj).2).1
  rw [← sum_sdiff hsub, sum_union hdis, sum_image fun i hi j hj =>
    hinj i ((hN i).1 hi).1 j ((hN j).1 hj).1 ((hN i).1 hi).2 ((hN j).1 hj).2,
    sum_congr rfl fun i hi => (hf i ((hN i).1 hi).1 ((hN i).1 hi).2).2, sum_neg_distrib,
    add_neg_cancel, add_zero]
  refine hμ.trans_le (single_le_sum (fun i hi => ?_) (mem_sdiff.2 ⟨hb, fun h => ?_⟩))
  · obtain ⟨hi, hi'⟩ := mem_sdiff.1 hi
    by_contra! h; exact hi' (mem_union_left _ ((hN i).2 ⟨hi, h⟩))
  · rcases mem_union.1 h with h | h
    · have := (hN b).1 h; omega
    · obtain ⟨j, hj, e⟩ := mem_image.1 h; exact hnb j ((hN j).1 hj).1 ((hN j).1 hj).2 e

section Sub2
variable {S : RSys} {D : ℕ} {F : Type} [Field F] [CharZero F] {c : Bracket D F} {R : RFr S c}
  (hc : IsSemisimple c) {W : Submodule F (Vec D F)}
include hc

/-- **Symmetry.** -/
theorem Sub.symm (hW : Sub R W) {Γ : Type} (τ : Γ → Tr R R)
    (hτ : ∀ g, ∀ x ∈ W, (τ g).f x ∈ W)
    (han : ∀ w : Fin S.r → ℤ, (∀ g, RSys.act (τ g).perm w = w) → w = 0)
    {b : Fin S.m} (hb : R.e b ∈ W) : R.e (S.neg b) ∈ W := by
  classical
  by_contra hnb
  let U := univ.filter fun i => R.e i ∈ W ∧ R.e (S.neg i) ∉ W
  have hU : ∀ i, i ∈ U ↔ R.e i ∈ W ∧ R.e (S.neg i) ∉ W := fun i => by simp [U]
  have hbU : b ∈ U := (hU b).2 ⟨hb, hnb⟩
  let χ : Fin S.m → ℤ := fun l => ∑ i ∈ U, pr S i l
  have hpos : 0 < χ b := by
    have key : ∀ i, ∃ l, i ∈ U → pr S i b < 0 →
        S.A l = S.A i + (-pr S i b) • S.A b ∧ l ∈ U := fun i => by
      by_cases h : i ∈ U ∧ pr S i b < 0
      · obtain ⟨hi, hni⟩ := (hU i).1 h.1
        obtain ⟨l, e, hl⟩ := hW.up hc hb hi h.2 hni
        exact ⟨l, fun _ _ => ⟨e, (hU l).2 hl⟩⟩
      · exact ⟨i, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose f hf using key
    have hμ : ∀ i ∈ U, pr S i b < 0 → pr S (f i) b = -pr S i b := fun i hi h => by
      rw [pr_shift (hf i hi h).1]; ring
    refine sum_pos_of_match U (fun i => pr S i b) f (fun i hi h => ⟨(hf i hi h).2, hμ i hi h⟩)
      (fun i hi j hj h h' e => S.inj ?_) hbU (by rw [pr_self]; norm_num) fun i hi h e => ?_
    · have h1 := hμ i hi h; have h2 := hμ j hj h'
      rw [e] at h1
      have h3 := (hf i hi h).1; rw [e, (hf j hj h').1, show pr S i b = pr S j b by omega] at h3
      exact (add_right_cancel h3).symm
    · have h1 := hμ i hi h
      rw [e, pr_self] at h1
      have h3 := (hf i hi h).1
      rw [e, ← h1] at h3
      have : i = S.neg b := S.inj (by
        rw [S.A_neg, eq_neg_iff_add_eq_zero]; rw [two_smul, ← add_assoc] at h3
        simpa using h3.symm)
      exact hnb (this ▸ ((hU i).1 hi).1)
  let w : Fin S.r → ℤ := ∑ l, χ l • S.cor l
  have hw : ∀ i, S.ev w i = ∑ l, χ l * pr S i l := fun i => by
    simp only [w, ev_sum', ev_smul']
  have hinv : ∀ g i, (τ g).perm i ∈ U ↔ i ∈ U := fun g i => by
    have : ∀ i, R.e ((τ g).perm i) ∈ W ↔ R.e i ∈ W := fun i => by
      have one : ∀ i, R.e i ∈ W → R.e ((τ g).perm i) ∈ W := fun i hi => by
        obtain ⟨u, hu, e⟩ := (τ g).rt_spec i
        exact hW.comp (hτ g _ hi) (by rw [e, Tr.perm_apply]; simpa using hu)
      refine ⟨fun h => ?_, one i⟩
      have := ((Set.toFinite {i | R.e i ∈ W}).injOn_iff_bijOn_of_mapsTo
        (fun i hi => one i hi)).1 (τ g).perm.injective.injOn
      obtain ⟨j, hj, e⟩ := this.surjOn h
      rwa [← (τ g).perm.injective e]
    rw [hU, hU, ← ((τ g).isAut hc hc).neg, this, this]
  have hχ : ∀ g l, χ ((τ g).perm l) = χ l := fun g l =>
    (sum_equiv (τ g).perm (fun i => (hinv g i).symm) fun i _ => (cor_perm hc (τ g) l i).symm).symm
  have h0 : w = 0 := han w fun g => S.ev_inj (funext fun i => by
    obtain ⟨i, rfl⟩ := (τ g).perm.surjective i
    rw [((τ g).isAut hc hc).ev_act, hw, hw]
    exact sum_equiv (τ g).perm (by simp) fun l _ => by rw [hχ, cor_perm hc])
  have h1 : ∑ i ∈ U, S.ev w i = ∑ l, χ l * χ l := by
    simp only [hw]; rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [← mul_sum]
  have h2 : 0 < ∑ l, χ l * χ l :=
    (mul_pos hpos hpos).trans_le (single_le_sum (fun l _ => mul_self_nonneg _) (mem_univ b))
  rw [← h1, h0] at h2
  simp [RSys.ev_apply] at h2

/-- **Nondegeneracy** of the Killing form on a symmetric subalgebra. -/
theorem Sub.eq_zero (hW : Sub R W) (hs : ∀ i, R.e i ∈ W → R.e (S.neg i) ∈ W) {x : Vec D F}
    (hx : x ∈ W) (h : ∀ y ∈ W, killing c x y = 0) : x = 0 := by
  have e := R.eq_cart (x := x) fun i => by
    by_contra hi
    have := h _ (hs i (hW.comp hx hi))
    rw [kil_e R hc] at this
    exact (mul_ne_zero hi (kil_opp_ne_zero R hc i)) this
  rw [e] at h ⊢
  rw [cart_eq_zero R hc fun t => h _ (hW.cart t)]; simp [RFr.cart]

end Sub2

end

end Shared.Tor
