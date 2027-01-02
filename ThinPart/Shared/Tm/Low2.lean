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

public import ThinPart.Shared.Tm.Low
public import ThinPart.Shared.Tm.Unif
public import ThinPart.Shared.Tm.Ar

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open AddSubgroup

section abs
variable {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G']

/-- Lower bounds on bounded quasi-idempotents give lower bounds everywhere. -/
def LowC (G : Type) [Group G] [Fintype G] (r : ℕ) (B A : ℝ) : Prop :=
  ∀ (m : Mass G) (Δ : ℝ), 0 ≤ Δ →
    (∀ (e : G → ℤ) (n : ℕ), QI e n → n + l1 e ≤ B → -Δ ≤ m.μ (idl' e)) →
    ∀ {X : Type} [MulAction G X] [Fintype X] (Z : AddSubgroup (X → ℤ)), Stb G Z → rk Z ≤ r →
      -(A * (m.K + Δ)) ≤ m.μ Z

theorem LowC.mono {r : ℕ} {B A B' A' : ℝ} (h : LowC G r B A) (hB : B ≤ B') (hA : A ≤ A') :
    LowC G r B' A' := fun m Δ hΔ hH _ _ _ Z hZ hr =>
  (neg_le_neg (mul_le_mul_of_nonneg_right hA (add_nonneg m.K0 hΔ))).trans
    (h m Δ hΔ (fun e n he hb => hH e n he (hb.trans hB)) Z hZ hr)

variable (G) in
theorem exists_lowC (r : ℕ) : ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ LowC G r B A := by
  obtain ⟨D⟩ := nonempty_models G
  obtain ⟨C, hC, hbd⟩ := D.exists_bound
  have h0 : ∀ i, (0 : ℝ) ≤ D.n i + l1 (D.e i) := fun i => add_nonneg (Nat.cast_nonneg _) (l1_nonneg _)
  have hκ : (0 : ℝ) ≤ Fintype.card D.κ * r := by positivity
  refine ⟨∑ i, (D.n i + l1 (D.e i)), C * r ^ 2 + Fintype.card D.κ * r,
    sum_nonneg fun i _ => h0 i, by positivity, fun m Δ hΔ hH X _ _ Z hZ hr => ?_⟩
  have h1 := (abs_le.1 (hbd Z hZ m)).1
  have hK := m.K0
  have hr' : (rk Z : ℝ) ≤ r := Nat.cast_le.2 hr
  have h2 : m.K * C * (rk Z) ^ 2 ≤ m.K * C * r ^ 2 := by gcongr
  have h3 : ∑ _i : D.κ, -(Δ * r) ≤ (D.ext fun i => m.μ (D.M i)).μ Z := by
    refine sum_le_sum fun i _ => ?_
    have a1 := hH _ _ (D.qi i) (single_le_sum (f := fun i => (D.n i : ℝ) + l1 (D.e i))
      (fun i _ => h0 i) (mem_univ i))
    have a2 : -Δ ≤ m.μ (D.M i) / nu (D.e i) (D.M i) := by
      rw [le_div_iff₀ (D.nu_pos i)]
      have : (1 : ℝ) ≤ nu (D.e i) (D.M i) := Nat.one_le_cast.2 (nu_self_pos (D.qi i) (D.simp i))
      nlinarith
    have a3 : (nu (D.e i) Z : ℝ) ≤ r := (Nat.cast_le.2 (nu_le _ hZ)).trans hr'
    nlinarith [Nat.cast_nonneg (α := ℝ) (nu (D.e i) Z)]
  rw [sum_const, card_univ, nsmul_eq_mul] at h3
  have h4 : 0 ≤ C * r ^ 2 * Δ + Fintype.card D.κ * r * m.K := by positivity
  linarith

/-- Transport of group ring elements. -/
def trG (φ : G' ≃* G) : (G' → ℤ) →+ (G → ℤ) where
  toFun z g := z (φ.symm g)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem trG_ga (φ : G' ≃* G) (g : G') (z : G' → ℤ) : trG φ (ga g z) = ga (φ g) (trG φ z) :=
  funext fun h => congrArg z (show g⁻¹ * φ.symm h = φ.symm ((φ g)⁻¹ * h) by simp)

theorem trG_orb (φ : G' ≃* G) (e x : G' → ℤ) : trG φ (orb e x) = orb (trG φ e) (trG φ x) := by
  rw [orb_app, orb_app, map_sum]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun g => ?_
  rw [map_zsmul, trG_ga]
  exact congrArg (· • _) (congrArg x (φ.symm_apply_apply g).symm)

theorem trG_inj (φ : G' ≃* G) {z : G' → ℤ} (h : trG φ z = 0) : z = 0 :=
  funext fun g => (congrArg z (φ.symm_apply_apply g)).symm.trans (congrFun h (φ g))

theorem pull_trG (φ : G' ≃* G) (m : Mass G) {Z : AddSubgroup (G' → ℤ)} (hZ : Stb G' Z) :
    (pull φ m).μ Z = m.μ (Z.map (trG φ)) := by
  let f : (G' → ℤ) →+ (G → ℤ) := trG φ
  have key : ∀ (g : G) (z : G' → ℤ), trG φ (grs φ.symm.toMonoidHom g z) = ga g (trG φ z) :=
    fun g z => by
      rw [ga_rs, trG_ga]
      exact congrArg (ga · _) (φ.apply_symm_apply g)
  have hf : LHom G (X := Rs φ.symm.toMonoidHom G') (Y := G) Z f := fun g z _ => key g z
  exact (m.map (X := Rs φ.symm.toMonoidHom G') (Y := G) (Z := Z) (f := f)
    (stb_rs (X := G') _ hZ) hf fun z _ => trG_inj φ).symm

theorem pull_idl (φ : G' ≃* G) (m : Mass G) (e : G' → ℤ) :
    (pull φ m).μ (idl' e) = m.μ (idl' (trG φ e)) := by
  have hs : (idl' e).map (trG φ) = idl' (trG φ e) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩; exact ⟨_, trivial, (trG_orb φ e x).symm⟩
    · rintro ⟨x, -, rfl⟩
      refine ⟨_, ⟨fun g => x (φ g), trivial, rfl⟩, ?_⟩
      rw [trG_orb]; congr 1; exact funext fun g => congrArg x (φ.apply_symm_apply g)
  rw [← hs, pull_trG φ m (stb_idl' e)]

theorem LowC.of_equiv {r : ℕ} {B A : ℝ} (φ : G' ≃* G) (h : LowC G' r B A) : LowC G r B A := by
  intro m Δ hΔ hH X _ _ Z hZ hr
  have h1 := h (pull φ m) Δ hΔ (fun e n he hb => by
    rw [pull_idl]
    refine hH _ n ⟨he.1, by rw [← trG_orb, he.2, map_nsmul]⟩ ?_
    rwa [show l1 (trG φ e) = l1 e from
      Fintype.sum_equiv φ.symm.toEquiv _ _ fun _ => rfl]) (X := Rs φ.toMonoidHom X) Z
    (stb_rs _ hZ) hr
  have h2 : (pull φ m).μ (X := Rs φ.toMonoidHom X) Z = m.μ Z := by
    have := m.map (X := X) (Y := Rs φ.symm.toMonoidHom (Rs φ.toMonoidHom X))
      (f := AddMonoidHom.id _) hZ
      (fun g z _ => show ga g z = grs φ.symm.toMonoidHom (X := Rs φ.toMonoidHom X) g z from
        ((ga_rs φ.symm.toMonoidHom (X := Rs φ.toMonoidHom X) g z).trans
          ((ga_rs φ.toMonoidHom (X := X) _ z).trans
            (congrArg (fun t => ga t z) (φ.apply_symm_apply g)))).symm) fun _ _ h => h
    exact (congrArg (m.μ (X := Rs φ.symm.toMonoidHom (Rs φ.toMonoidHom X))) (map_id' Z)).symm.trans
      this
  rwa [h2] at h1

theorem exists_lowC_unif (n r : ℕ) : ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧
    ∀ (G : Type) [Group G] [Fintype G], Fintype.card G ≤ n → LowC G r B A := by
  let I := Σ j : Fin (n + 1), Subgroup (Equiv.Perm (Fin j))
  choose B A hB0 hA0 hA using fun i : I => exists_lowC i.2 r
  refine ⟨∑ i, B i, ∑ i, A i, sum_nonneg fun i _ => hB0 i, sum_nonneg fun i _ => hA0 i,
    fun G _ _ hn => ?_⟩
  let f : G →* Equiv.Perm (Fin (Fintype.card G)) :=
    (Fintype.equivFin G).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
  have hf : Function.Injective f :=
    (Fintype.equivFin G).permCongrHom.injective.comp MulAction.toPerm_injective
  have key : ∀ (j : Fin (n + 1)) (S : Subgroup (Equiv.Perm (Fin j))), (S ≃* G) →
      LowC G r (∑ i, B i) (∑ i, A i) :=
    fun j S ψ => (LowC.of_equiv ψ (hA ⟨j, S⟩)).mono
      (single_le_sum (f := B) (fun i _ => hB0 i) (mem_univ (⟨j, S⟩ : I)))
      (single_le_sum (f := A) (fun i _ => hA0 i) (mem_univ (⟨j, S⟩ : I)))
  exact key ⟨Fintype.card G, Nat.lt_succ_of_le hn⟩ f.range (MonoidHom.ofInjective hf).symm

end abs


section fld
open NumberField NumberField.InfinitePlace
open LieArith (ab ab_mul ab_one ab_pos ab_sub_le card_place_le eq_zero_of_ab_lt_one)
variable {K : Type} [Field K] [NumberField K]

variable (K) in
/-- Reduction of units modulo `4`. -/
def red4 : Additive (𝓞 K)ˣ →+ Additive (𝓞 K ⧸ Ideal.span {((4 : ℕ) : 𝓞 K)})ˣ :=
  MonoidHom.toAdditive (Units.map (Ideal.Quotient.mk _).toMonoidHom)

variable (K) in
/-- The points of the extended unit lattice whose unit is `1` modulo `4`. -/
def cong4 : AddSubgroup (InfinitePlace K → ℤ) := ((red4 K).ker.map ofU).comap (uval K)

theorem idx_cong4 : IdxLe (cong4 K) ⊤ (4 ^ finrank ℚ K) := by
  set I := Ideal.span {((4 : ℕ) : 𝓞 K)}
  have hc : Nat.card (𝓞 K ⧸ I) = 4 ^ finrank ℚ K := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast, Ideal.absNorm_apply,
      Submodule.cardQuot_apply]
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  have h : IdxLe (red4 K).ker ⊤ (4 ^ finrank ℚ K) := by
    rw [IdxLe, relIndex_top_right, index_ker, ← hc]
    have : Finite (Additive (𝓞 K ⧸ I)ˣ) := inferInstanceAs (Finite (𝓞 K ⧸ I)ˣ)
    exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective (fun x => ((x.1.toMul : (𝓞 K ⧸ I)ˣ) : _))
      fun x y h => Subtype.ext (Additive.toMul.injective (Units.ext h))⟩
  exact IdxLe.of_map (uval K) (h.map (ofU (K := K))) (T := cong4 K) (fun c _ => by
    rw [← AddMonoidHom.range_eq_map]; exact uval_mem c) fun _ _ h => h

theorem eq_zero_of_cong4 {c : InfinitePlace K → ℤ} (hc : c ∈ cong4 K)
    (h : ‖rowE (umat K) c‖ < 1) : c = 0 := by
  have h := (pi_norm_lt_iff one_pos).1 h
  rw [uemb_eq] at h
  obtain ⟨u, hu, e⟩ := hc
  have t0 : uext c = 0 := by
    by_contra ht
    have s1 := sum_wlog (uval_mem c) (uext c)
    have s2 : |∑ w, wlog (uval K c) (uext c) w| < ∑ _w : InfinitePlace K, (1 : ℝ) :=
      (abs_sum_le_sum_abs _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty fun w _ => h w)
    rw [s1, abs_mul, Nat.abs_cast, sum_const, card_univ, nsmul_one] at s2
    have s3 : (1 : ℝ) ≤ |(uext c : ℝ)| := by exact_mod_cast Int.one_le_abs ht
    have s4 : (Fintype.card (InfinitePlace K) : ℝ) ≤ finrank ℚ K := Nat.cast_le.2 card_place_le
    nlinarith [Nat.cast_nonneg (α := ℝ) (finrank ℚ K)]
  have hd : ((4 : ℕ) : 𝓞 K) ∣ (u.toMul : 𝓞 K) - 1 :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [map_sub, map_one, sub_eq_zero]; exact congrArg (fun x => Units.val (Additive.toMul x)) (AddMonoidHom.mem_ker.1 hu)))
  obtain ⟨x, hx⟩ := hd
  have x0 : x = 0 := eq_zero_of_ab_lt_one fun w => by
    by_contra hx1
    have b1 := ab_sub_le w (u.toMul : 𝓞 K) 1
    rw [hx, ab_mul, ab_one, show ab w ((4 : ℕ) : 𝓞 K) = 4 by rw [ab, map_natCast, InfinitePlace.map_natCast]; rfl] at b1
    have b2 := (abs_lt.1 (h w)).2
    rw [← e, t0, wlog, Int.cast_zero, add_zero] at b2
    have b3 : 1 < lgH w (ofU u) :=
      (lt_log_iff_exp_lt (ab_pos w u.toMul.ne_zero)).2 (exp_one_lt_three.trans_le (by
        change 3 ≤ ab w _; linarith))
    have b4 : (1 : ℝ) ≤ w.mult := Nat.one_le_cast.2 mult_pos
    nlinarith
  rw [x0, mul_zero, sub_eq_zero] at hx
  obtain rfl : u = 0 := Additive.toMul.injective (Units.ext hx)
  refine (emb_rowE adet_umat_ne).inj ?_
  rw [uemb_eq, ← e, t0, map_zero, map_zero, wlog_zero]

end fld


open NumberField in
/-- **Lower bound for regulators.** -/
theorem exists_neg_le_log_reg (n r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
      [IsGalois k L], finrank k L ≤ n →
      ∀ {X : Type} [MulAction (L ≃ₐ[k] L) X] [Fintype X] (Z : AddSubgroup (X → ℤ)),
        Stb (L ≃ₐ[k] L) Z → rk Z ≤ r → -(C * finrank ℚ k) ≤ log (reg (urz k L) Z) := by
  obtain ⟨B, A, hB, hA, hlow⟩ := exists_lowC_unif n r
  refine ⟨A * (6 + 2 * B) * n, by positivity, fun k L _ _ _ _ _ _ hn X _ _ Z hZ hr => ?_⟩
  have hcard : Fintype.card (L ≃ₐ[k] L) ≤ n := by
    rwa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  set d : ℝ := (finrank ℚ L : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hΩ : (Fintype.card (InfinitePlace L) : ℝ) ≤ d := Nat.cast_le.2 LieArith.card_place_le
  have key := hlow _ hcard (regMass (urz k L)) ((4 + 2 * B) * d) (by positivity)
    (fun e m he hb => ?_) Z hZ hr
  · have hK : (regMass (urz k L)).K ≤ 2 * d := by
      change ((finrank ℤ (InfinitePlace L → ℤ) + finrank ℤ (InfinitePlace L → ℤ) : ℕ) : ℝ) ≤ _
      rw [finrank_fintype_fun_eq_card]; push_cast; linarith
    have k1 := mul_le_mul_of_nonneg_left hK hA
    have k2 : A * (6 + 2 * B) * d ≤ A * (6 + 2 * B) * (n * finrank ℚ k) :=
      mul_le_mul_of_nonneg_left (finrank_le_mul hn) (by positivity)
    change _ ≤ log (reg (urz k L) Z) at key
    linarith
  · change _ ≤ log (reg (urz k L) (idl' e))
    have b := le_reg_qi (urz k L) he idx_cong4 fun _ => eq_zero_of_cong4
    have hreg := (urz k L).reg_pos (stb_idl' e)
    have hl := l1_nonneg e
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 he.1.bot_lt
    have b' := log_le_log (by positivity) b
    rw [log_pow, one_div, log_inv, log_mul (by positivity) (by positivity),
      log_mul (by positivity) hreg.ne', Nat.cast_pow, log_pow, log_pow] at b'
    have c1 : log (l1 e + 1) ≤ B := by
      have := log_le_sub_one_of_pos (show 0 < l1 e + 1 by positivity); linarith
    have c2 : log m ≤ B := by have := log_le_self hm.le; linarith
    have c3 : log ((4 : ℕ) : ℝ) ≤ 4 := log_le_self (by positivity)
    have c4 : (Fintype.card (InfinitePlace L) : ℝ) * (log (l1 e + 1) + log m) ≤ d * (2 * B) :=
      (mul_le_mul_of_nonneg_left (show log (l1 e + 1) + log m ≤ 2 * B by linarith)
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hΩ (by positivity))
    have c5 := mul_le_mul_of_nonneg_left c3 hd0
    rw [← hd] at b'
    linarith

end

end Shared.Tm
