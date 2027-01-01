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
import all OddDegreeKernel.NonabelianLayers.Assemble

/-! # Further local lemmas for abelian layers -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.NA

noncomputable section

open OddDegreeKernel Inputs Filter Topology

variable {Z : Setup} {v : Place}

theorem pow_sub_one_aux {k : ℕ} (hk : 1 ≤ k) {A : M3 Z (Kv v)} (hA : MDp k A) (m : ℕ) :
    MDp (k + 1) ((1 + A) ^ m - 1 - m • A) := by
  induction m with
  | zero => intro i j; simpa using Dp.zero (v := v) (k + 1)
  | succ m ih =>
    have hB : MDp k ((1 + A) ^ m - 1) := by
      simpa using (ih.mono (Nat.le_succ k)).add (hA.nsmul m)
    have : (1 + A) ^ (m + 1) - 1 - (m + 1) • A =
        ((1 + A) ^ m - 1 - m • A) + ((1 + A) ^ m - 1) * A := by
      rw [pow_succ, succ_nsmul]; noncomm_ring
    rw [this]; exact ih.add ((hB.mul hA).mono (by omega))

theorem dp_prime : Dp v 1 (v.prime : Kv v) := by simpa using Dp.self (v := v) 1

theorem pow_prime_mem_Cg {k : ℕ} (hk : 1 ≤ k) {g : G3 Z v} (hg : g ∈ Cg Z v k) :
    g ^ v.prime ∈ Cg Z v (k + 1) := by
  have h := pow_sub_one_aux hk hg v.prime
  rw [add_sub_cancel] at h
  have h2 : MDp (k + 1) (v.prime • (mat g - 1)) := fun i j => by
    rw [Matrix.smul_apply, nsmul_eq_mul, add_comm]
    exact dp_prime.mul (hg i j)
  rw [mem_Cg, mat_pow]; simpa using h.add h2

theorem pow_pow_mem_Cg {k : ℕ} (hk : 1 ≤ k) {g : G3 Z v} (hg : g ∈ Cg Z v k) (j : ℕ) :
    g ^ v.prime ^ j ∈ Cg Z v (k + j) := by
  induction j with
  | zero => simpa using hg
  | succ j ih => rw [pow_succ, pow_mul]; exact pow_prime_mem_Cg (k := k + j) (by omega) ih

/-! ## Vectors -/

theorem dp2_zero (n : ℕ) : Dp2 n (0 : Vc Z v) := fun _ => Dp.zero n

theorem dp2_neg {n : ℕ} {x : Vc Z v} (hx : Dp2 n x) : Dp2 n (-x) := fun i => (hx i).neg

theorem sc_mem {c x : Vc Z v} (hc : Dp2 0 c) (hx : Dp2 0 x) : Dp2 0 (sc c x) :=
  fun i => (hx i).mul_left (hc i).mem

theorem Dp2.mul_left {n : ℕ} {c x : Vc Z v} (hx : Dp2 n x) (hc : Dp2 0 c) : Dp2 n (sc c x) :=
  fun i => (hx i).mul_left (hc i).mem

theorem Dp2.sub {n : ℕ} {x y : Vc Z v} (hx : Dp2 n x) (hy : Dp2 n y) : Dp2 n (x - y) :=
  fun i => (hx i).sub (hy i)

theorem Dp2.add {n : ℕ} {x y : Vc Z v} (hx : Dp2 n x) (hy : Dp2 n y) : Dp2 n (x + y) :=
  fun i => (hx i).add (hy i)

theorem Dp2.mono {m n : ℕ} {x : Vc Z v} (h : m ≤ n) (hx : Dp2 n x) : Dp2 m x :=
  fun i => (hx i).mono h

theorem dp2_single {n : ℕ} (i : Ix Z) {c : Kv v} (hc : Dp v n c) :
    Dp2 n (Pi.single i c : Vc Z v) := fun j => by
  by_cases h : j = i
  · subst h; simpa using hc
  · simpa [h] using Dp.zero (v := v) n

theorem sc_sub (c x y : Vc Z v) : sc c (x - y) = sc c x - sc c y := by
  ext; simp [sc, mul_sub]

theorem sc_add (c x y : Vc Z v) : sc c (x + y) = sc c x + sc c y := by
  ext; simp [sc, mul_add]

theorem sc_sc (c c' x : Vc Z v) : sc c (sc c' x) = sc (sc c c') x := by
  ext; simp [sc, mul_assoc]

theorem sc_comm (c x : Vc Z v) : sc c x = sc x c := by ext; simp [sc, mul_comm]

theorem sc_one (x : Vc Z v) : sc 1 x = x := by ext; simp [sc]

theorem sc_single (c : Vc Z v) (i : Ix Z) (a : Kv v) :
    sc c (Pi.single i a) = Pi.single i (c i * a) := by
  ext j
  by_cases h : j = i
  · subst h; simp [sc]
  · simp [sc, h]

/-! ## The torus -/

namespace Tor

theorem r_mem (t : Tor Z v) : Dp2 0 t.r := fun i => Dp.zero_iff.2 (t.r_mem' i)

theorem r_mul (t t' : Tor Z v) : (t * t').r = sc t.r t'.r := by
  ext; simp [r, rt, sc, mul_div_mul_comm]

theorem r_one : (1 : Tor Z v).r = 1 := by
  funext i; exact div_one (1 : Kv v)

theorem rr_eq_iff (n : ℕ) (t t' : Tor Z v) : rr v n t = rr v n t' ↔ Dp2 n (t.r - t'.r) := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [Units.ext_iff, rr_coe, rr_coe, red_eq_iff (t.r_mem' i) (t'.r_mem' i)]; rfl

theorem not_dp_val {n : ℕ} (hn : 1 ≤ n) (u : (ZMod (v.prime ^ n))ˣ) :
    ¬ Dp v 1 ((u : ZMod (v.prime ^ n)).val : Kv v) := by
  rw [← dvd'_red_iff hn (natCast_mem _ _), red_val]; exact not_dvd'_of_isUnit u.isUnit hn

/-- A lift of a unit. -/
def liftU {n : ℕ} (hn : 1 ≤ n) (u : (ZMod (v.prime ^ n))ˣ) : (Ov v)ˣ :=
  ⟨⟨_, natCast_mem _ _⟩, ⟨_, inv_mem_of_not_dp (natCast_mem _ _) (not_dp_val hn u)⟩,
    Subtype.ext (mul_inv_cancel₀ (ne_zero_of_not_dp (not_dp_val hn u))),
    Subtype.ext (inv_mul_cancel₀ (ne_zero_of_not_dp (not_dp_val hn u)))⟩

theorem red_liftU {n : ℕ} (hn : 1 ≤ n) (u : (ZMod (v.prime ^ n))ˣ) :
    Units.map (redHom v n).toMonoidHom (liftU hn u) = u := Units.ext (red_val _)

/-- The torus element with tail `u`. -/
def ofT (u : Ix Z → (Ov v)ˣ) : Tor Z v := ⟨tord u, show ∏ o, tord u o = 1 by simp⟩

theorem rd_ofT (n : ℕ) (u : Ix Z → (Ov v)ˣ) :
    rd v n (ofT u) = tord fun i => Units.map (redHom v n).toMonoidHom (u i) := by
  funext o
  rcases o with _ | i
  · change Units.map _ (∏ i, u i)⁻¹ = _
    rw [map_inv, map_prod]; rfl
  · rfl

end Tor

/-- The ratios of torus elements in `Ξ`. -/
abbrev RG (Z : Setup) (v : Place) (n : ℕ) : Type := (Tor.rr (Z := Z) v n).range

theorem exists_ratio_pow {ι : Type} {G : Type*} [Fintype ι] [CommRing G] (x : ι → Gˣ) :
    ∃ u : ι → Gˣ, NA.ratio (tord u) = x ^ (Fintype.card ι + 1) := by
  refine ⟨fun i => (∏ j, x j) / x i ^ (Fintype.card ι + 1), ?_⟩
  have h : (∏ i, (∏ j, x j) / x i ^ (Fintype.card ι + 1))⁻¹ = ∏ j, x j := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow,
      inv_div, pow_succ, mul_div_cancel_left]
  funext i
  rw [NA.ratio, tord_none, tord_some, h, div_div_cancel]; rfl

theorem pow_mem_range {n : ℕ} (hn : 1 ≤ n) (x : Xi (Ix Z) v.prime n) :
    x ^ (Fintype.card (Ix Z) + 1) ∈ (Tor.rr (Z := Z) v n).range := by
  obtain ⟨u, hu⟩ := exists_ratio_pow x
  refine ⟨Tor.ofT fun i => Tor.liftU hn (u i), ?_⟩
  rw [Tor.rr_apply, Tor.rd_ofT]
  simpa only [Tor.red_liftU] using hu

theorem le_card_RG {n : ℕ} (hv : 7 ≤ v.prime) (hlt : Fintype.card (Ix Z) + 1 < v.prime)
    (hn : 1 ≤ n) : (v.prime ^ (n - 1)) ^ 4 ≤ Nat.card (RG Z v n) := by
  have := ZMod.isCyclic_units_of_prime_pow v.prime (prime_prime v) (by omega) n
  set m := Fintype.card (Ix Z) + 1 with hm
  let f : (ZMod (v.prime ^ n))ˣ →* (ZMod (v.prime ^ n))ˣ := powMonoidHom m
  have h1 : v.prime ^ (n - 1) ≤ Nat.card f.range := by
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow (prime_prime v) hn]
    have hg : 0 < Nat.gcd (v.prime ^ (n - 1) * (v.prime - 1)) m := Nat.gcd_pos_of_pos_right _ (by omega)
    rw [Nat.le_div_iff_mul_le hg]
    exact Nat.mul_le_mul_left _ ((Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)).trans (by omega))
  have h2 : Nat.card (Ix Z → f.range) ≤ Nat.card (RG Z v n) := by
    refine Nat.card_le_card_of_injective (fun y => ⟨fun i => (y i).1, ?_⟩) fun y y' e => ?_
    · choose x hx using fun i => (y i).2
      have : (fun i => ((y i).1 : (ZMod (v.prime ^ n))ˣ)) = x ^ m := funext fun i => (hx i).symm
      rw [this]; exact pow_mem_range hn x
    · funext i; exact Subtype.ext (congrFun (congrArg Subtype.val e) i)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Ix Z)] at h2
  exact (Nat.pow_le_pow_left h1 4).trans
    ((Nat.pow_le_pow_right Nat.card_pos (four_le_card Z)).trans h2)

/-- The number of cycles of `t` on the ratios. -/
theorem le_card_cycles_RG {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) {t : Tor Z v}
    (ht : GoodT k (Tor.rd v n t)) :
    v.prime ^ n ≤ Nat.card (Cycles ((Tor.rr v n).rangeRestrict t)) := by
  have e2 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers ((Tor.rr v n).rangeRestrict t))
  rw [Nat.card_zpowers, ← Subgroup.orderOf_coe] at e2
  change _ = _ * orderOf (ratio (Tor.rd v n t)) at e2
  rw [ht.orderOf_ratio hk hkn] at e2
  have e4 := le_card_RG (Z := Z) (v := v) (n := n) ht.seven ht.lt (by omega)
  refine Nat.le_of_mul_le_mul_right (le_trans ?_ (e4.trans e2.le))
    (pow_pos (prime_prime v).pos (n - k))
  have hp := (prime_prime v).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right hp (by omega)

/-! ## Normal generation -/

section Gen

variable {N : Subgroup (G3 Z v)} [N.Normal]

theorem comm_mem_N {a b : G3 Z v} (h : a ∈ N ∨ b ∈ N) : a * b * a⁻¹ * b⁻¹ ∈ N := by
  rcases h with h | h
  · rw [show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
    exact mul_mem h (‹N.Normal›.conj_mem _ (inv_mem h) b)
  · exact mul_mem (‹N.Normal›.conj_mem _ h a) (inv_mem h)

theorem allTv_right {i j l : Option (Ix Z)} {h : i ≠ j} (H1 : tv h (1 : Kv v) ∈ N)
    (hjl : j ≠ l) (hil : i ≠ l) : AllTv N hil := fun c => by
  have := comm_mem_N (b := tv hjl c) (Or.inl H1)
  rwa [tv_comm h hjl hil, one_mul] at this

theorem allTv_left {i j l : Option (Ix Z)} {h : i ≠ j} (H1 : tv h (1 : Kv v) ∈ N)
    (hli : l ≠ i) (hlj : l ≠ j) : AllTv N hlj := fun c => by
  have := comm_mem_N (a := tv hli c) (Or.inr H1)
  rwa [tv_comm hli h hlj, mul_one] at this

/-- A normal subgroup containing one transvection of the unipotent row is everything. -/
theorem eq_top_of_un {i : Ix Z} (hm : un (Pi.single i (1 : Kv v)) ∈ N) : N = ⊤ := by
  rw [un_single] at hm
  obtain ⟨j, hj⟩ := exists_ne i
  have h : none ≠ some i := (Option.some_ne_none i).symm
  have hil : none ≠ some j := (Option.some_ne_none j).symm
  have hjl : some i ≠ some j := fun e => hj (Option.some_injective _ e).symm
  have H1 := allTv_right (allTv_right hm hjl hil 1) hjl.symm h
  have H2 := allTv_left (allTv_right (allTv_left (H1 1) hil.symm hjl.symm 1) h.symm hil.symm 1)
    hjl h.symm
  have row : ∀ b (hb : none ≠ b), AllTv N hb := fun b hb => by
    by_cases e : some i = b
    · subst e; exact H1
    · exact allTv_right (H1 1) e hb
  have col : ∀ a (ha : a ≠ none), AllTv N ha := fun a ha => by
    by_cases e : a = some i
    · subst e; exact H2
    · exact allTv_left (H2 1) e ha
  refine eq_top_of_tv_mem fun a b hab c => ?_
  by_cases ha : none = a
  · subst ha; exact row b hab c
  by_cases hb : b = none
  · subst hb; exact col a hab c
  simpa using tv_mem_of_comm (Ne.symm ha) (Ne.symm hb) hab (col a _ c) (row b _ 1)

end Gen

/-! ## Splitting neighbourhoods -/

/-- A neighbourhood of `1` contains some `K_v(a)` and `K(n)` outside `v`. -/
theorem Ctx.exists_split (W : Ctx Z) {v : Place} {U : Set W.X.A} (hU : U ∈ 𝓝 (1 : W.X.A)) :
    ∃ (a : ℕ) (n : Lev), ¬ v.prime ∣ n.1 ∧
      (∀ g, Z.InK v a g → W.X.incl v g ∈ U) ∧ (W.Uo v n : Set W.X.A) ⊆ U := by
  obtain ⟨n, hn⟩ := W.exists_K_sub hU
  have hnd := Nat.not_dvd_ordCompl (prime_prime v) n.2
  refine ⟨n.1.factorization v.prime, ⟨_, (Nat.ordCompl_pos v.prime n.2).ne'⟩, hnd,
    fun g hg => hn (W.incl_mem_K.2 hg), fun x hx => hn (W.mem_K.2 fun w => ?_)⟩
  by_cases h : w = v
  · subst h; rw [(W.mem_Uo.1 hx).2]; exact inK_one _ _
  · have := W.mem_K.1 (W.mem_Uo.1 hx).1 w
    have hne : w.prime ≠ v.prime := fun e => not_dvd_pow_of_ne h 1 (by rw [e, pow_one])
    rwa [Setup.InKn, Nat.factorization_ordCompl, Finsupp.erase_ne hne] at this

theorem Site.exists_split {W : Ctx Z} (S : Site W) {U : Set W.X.A} (hU : U ∈ 𝓝 (1 : W.X.A)) :
    ∃ (a : ℕ) (n : Lev), ¬ S.v.prime ∣ n.1 ∧
      (∀ g ∈ Cg Z S.v a, S.inc g ∈ U) ∧ (W.Uo S.v n : Set W.X.A) ⊆ U := by
  obtain ⟨a, n, h1, h2, h3⟩ := W.exists_split (v := S.v) hU
  exact ⟨a, n, h1, fun g hg => h2 _ (S.inK_symm.2 hg), h3⟩

end

end LayerPart.NA
