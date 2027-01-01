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

public import FunctionFieldKernel.Algebra.Glue

/-!
# Levels, local congruence subgroups and the local description of `Γ(lev)`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField Submodule IsLocalRing

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc}

/-! ### Exponents -/

theorem emult_eq_expo (v : FP Fc) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) :
    emultiplicity v.asIdeal I = expo v I := by
  rw [expo, UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI,
    normalize_eq]

theorem le_expo_iff (v : FP Fc) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) (n : ℕ) :
    n ≤ expo v I ↔ I ≤ v.asIdeal ^ n := by
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity, emult_eq_expo v hI, Nat.cast_le]

theorem le_pow_expo (v : FP Fc) (I : Ideal (OInt Fc)) : I ≤ v.asIdeal ^ expo v I := by
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_le
  · exact (le_expo_iff v hI _).1 le_rfl

theorem expo_eq_zero_iff (v : FP Fc) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) :
    expo v I = 0 ↔ ¬ I ≤ v.asIdeal := by
  rw [← Nat.lt_one_iff, ← not_le, le_expo_iff v hI, pow_one]

theorem expo_mul (v : FP Fc) {I J : Ideal (OInt Fc)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    expo v (I * J) = expo v I + expo v J := by
  have := emultiplicity_mul (a := I) (b := J) v.prime
  rw [emult_eq_expo v (mul_ne_zero hI hJ), emult_eq_expo v hI, emult_eq_expo v hJ] at this
  exact_mod_cast this

theorem expo_top (v : FP Fc) : expo v (⊤ : Ideal (OInt Fc)) = 0 :=
  (expo_eq_zero_iff v top_ne_bot).2 fun h => v.isPrime.ne_top (top_le_iff.1 h)

theorem expo_self (v : FP Fc) : expo v v.asIdeal = 1 := by
  have := emultiplicity_pow_self_of_prime v.prime 1
  rw [pow_one, emult_eq_expo v v.ne_bot] at this; exact_mod_cast this

theorem expo_pow (v : FP Fc) (n : ℕ) : expo v (v.asIdeal ^ n) = n := by
  have := emultiplicity_pow_self_of_prime v.prime n
  rw [emult_eq_expo v (pow_ne_zero n v.ne_bot)] at this; exact_mod_cast this

theorem expo_mono (v : FP Fc) {I J : Ideal (OInt Fc)} (hI : I ≠ ⊥) (h : I ≤ J) : expo v J ≤ expo v I :=
  (le_expo_iff v hI _).2 (h.trans (le_pow_expo v J))

theorem finite_expo_ne (I : Ideal (OInt Fc)) (hI : I ≠ ⊥) : {v : FP Fc | expo v I ≠ 0}.Finite :=
  (Ideal.finite_factors hI).subset fun v hv =>
    Ideal.dvd_iff_le.2 (not_not.1 (mt (expo_eq_zero_iff v hI).2 hv))

theorem norm_int_eq_expo (v : FP Fc) {r : OInt Fc} (hr : r ≠ 0) :
    ‖emb v (r : Fc)‖ = ‖pi v ^ expo v (Ideal.span {r})‖ := by
  have hs : Ideal.span {r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hr
  have e : Valued.v (emb v (r : Fc)) = Valued.v (pi v ^ expo v (Ideal.span {r})) := by
    rw [val_emb_int, v.intValuation_eq_exp_neg_multiplicity hr, expo,
      count_normalizedFactors_eq_multiplicity hs, map_pow, val_pi, ← WithZero.exp_nsmul]; simp
  exact le_antisymm (nle_iff.2 e.le) (nle_iff.2 e.ge)

theorem exists_gen (v : FP Fc) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) :
    ∃ r ∈ I, r ≠ 0 ∧ ‖emb v (r : Fc)‖ = ‖pi v ^ expo v I‖ := by
  have : ¬ I ≤ v.asIdeal ^ (expo v I + 1) := fun h =>
    Nat.not_succ_le_self _ ((le_expo_iff v hI _).2 h)
  obtain ⟨r, hr, hr'⟩ := IsConcreteLE.not_le_iff_exists.1 this
  have hr0 : r ≠ 0 := fun e => hr' (e ▸ zero_mem _)
  have hs : Ideal.span {r} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hr0
  refine ⟨r, hr, hr0, ?_⟩
  rw [norm_int_eq_expo v hr0, le_antisymm (not_lt.1 fun h => hr' (Ideal.span_singleton_le_iff_mem _
    |>.1 ((le_expo_iff v hs _).1 h))) (expo_mono v hs ((Ideal.span_singleton_le_iff_mem _).2 hr))]

/-! ### The maximal ideal of `O_v` -/

/-- The uniformizer in `O_v`. -/
def piO (v : FP Fc) : Ov v := ⟨pi v, mem_Ov.2 (norm_pi_lt v).le⟩

theorem pi_pow_ne (v : FP Fc) (n : ℕ) : pi v ^ n ≠ 0 := pow_ne_zero _ (pi_ne_zero v)

theorem norm_pi_pow_le (v : FP Fc) (n : ℕ) : ‖pi v ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_pi_lt v).le

theorem maxIdeal_eq (v : FP Fc) : maximalIdeal (Ov v) = Ideal.span {piO v} := by
  ext x
  rw [Ideal.mem_span_singleton, mem_maximalIdeal, mem_nonunits_iff,
    adicCompletionIntegers.isUnit_iff_valued_eq_one]
  constructor
  · intro hx
    have h1 : ‖(x : Kv v)‖ < 1 := nlt_one_iff.2 (lt_of_le_of_ne x.2 hx)
    have h2 : ‖(x : Kv v) / pi v‖ ≤ 1 := by
      rw [norm_div]; exact (div_le_one (norm_pi_pos v)).2 (norm_le_pi_of_lt_one h1)
    exact ⟨⟨_, mem_Ov.2 h2⟩, Subtype.ext (mul_div_cancel₀ _ (pi_ne_zero v)).symm⟩
  · rintro ⟨y, rfl⟩ h
    have : ‖pi v * (y : Kv v)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_Ov.1 y.2)).trans_lt (norm_pi_lt v)
    exact (nlt_one_iff.1 this).ne h

theorem span_smul_eq {R F : Type} [CommRing R] [Field F] [Algebra R F] {a b : F} (r : R)
    (L : Submodule R (Q F a b)) : Ideal.span {r} • L = scale (algebraMap R F r) L := by
  refine le_antisymm (smul_le.2 fun s hs x hx => ?_) (scale_le fun x hx => ?_)
  · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [mul_smul, rsmul r]; exact smul_mem _ t (smul_mem_scale _ hx)
  · rw [← rsmul]; exact smul_mem_smul (Ideal.mem_span_singleton_self r) hx

/-- `ϖ^n L`. -/
abbrev deep {v : FP Fc} {c d : Kv v} (n : ℕ) (L : Submodule (Ov v) (Q (Kv v) c d)) := scale (pi v ^ n) L

theorem maxIdeal_pow_smul {v : FP Fc} {c d : Kv v} (n : ℕ) (L : Submodule (Ov v) (Q (Kv v) c d)) :
    (maximalIdeal (Ov v) ^ n) • L = deep n L := by
  rw [maxIdeal_eq, Ideal.span_singleton_pow, span_smul_eq, map_pow]; rfl

section Deep
variable {v : FP Fc} {c d : Kv v} {L : Submodule (Ov v) (Q (Kv v) c d)}

theorem deep_zero : deep 0 L = L := by rw [deep, pow_zero, scale_one]

theorem deep_anti {m n : ℕ} (h : m ≤ n) : deep n L ≤ deep m L :=
  scale_mono_norm (pi_pow_ne v m) (by
    rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (norm_pi_lt v).le h) L

theorem deep_le (n : ℕ) : deep n L ≤ L := scale_le_of_le_one (norm_pi_pow_le v n) L

theorem mul_mem_deep {n : ℕ} (hL : IsOrder L) {x y : Q (Kv v) c d} (hx : x ∈ L)
    (hy : y ∈ deep n L) : x * y ∈ deep n L :=
  let ⟨z, hz, e⟩ := hy; ⟨x * z, hL.mul_mem hx hz, by rw [← e, smulLin_apply, smulLin_apply, mul_smul_comm]⟩

theorem deep_mul_mem {n : ℕ} (hL : IsOrder L) {x y : Q (Kv v) c d} (hx : x ∈ deep n L)
    (hy : y ∈ L) : x * y ∈ deep n L :=
  let ⟨z, hz, e⟩ := hx; ⟨z * y, hL.mul_mem hz hy, by rw [← e, smulLin_apply, smulLin_apply, smul_mul_assoc]⟩

theorem deep_mul_deep {m n : ℕ} (hL : IsOrder L) {x y : Q (Kv v) c d} (hx : x ∈ deep m L)
    (hy : y ∈ deep n L) : x * y ∈ deep (m + n) L :=
  let ⟨z, hz, e⟩ := hx; let ⟨w, hw, e'⟩ := hy
  ⟨z * w, hL.mul_mem hz hw, by
    rw [← e, ← e', smulLin_apply, smulLin_apply, smulLin_apply, smul_mul_smul_comm, pow_add]⟩

theorem star_mem_deep {n : ℕ} (hL : IsOrder L) {x : Q (Kv v) c d} (hx : x ∈ deep n L) :
    star x ∈ deep n L :=
  let ⟨z, hz, e⟩ := hx; ⟨star z, hL.lstar hz, by rw [← e, smulLin_apply, smulLin_apply, star_smul']⟩

/-- The congruence subgroup `K_v(n)` of a local order. -/
def Kc (hL : IsOrder L) (n : ℕ) : Subgroup (SL1 c d) where
  carrier := {g | g.val - 1 ∈ deep n L}
  one_mem' := by change (1 : Q (Kv v) c d) - 1 ∈ deep n L; rw [sub_self]; exact zero_mem _
  mul_mem' {g h} hg hh := by
    change g.val * h.val - 1 ∈ deep n L
    have hg1 : g.val ∈ L := by simpa using add_mem (deep_le n hg) hL.one_mem
    rw [show g.val * h.val - 1 = g.val * (h.val - 1) + (g.val - 1) by noncomm_ring]
    exact add_mem (mul_mem_deep hL hg1 hh) hg
  inv_mem' {g} hg := by
    change star g.val - 1 ∈ deep n L
    have := star_mem_deep hL hg
    rwa [star_sub, star_one] at this

theorem mem_Kc {hL : IsOrder L} {n : ℕ} {g : SL1 c d} : g ∈ Kc hL n ↔ g.val - 1 ∈ deep n L :=
  Iff.rfl

theorem mem_Kc_zero {hL : IsOrder L} {g : SL1 c d} : g ∈ Kc hL 0 ↔ g.val ∈ L := by
  rw [mem_Kc, deep_zero, sub_mem_iff_left _ hL.one_mem]

theorem Kc_anti (hL : IsOrder L) {m n : ℕ} (h : m ≤ n) : Kc hL n ≤ Kc hL m := fun _ hg => deep_anti h hg

theorem conj_mem_Kc {hL : IsOrder L} {n : ℕ} {k g : SL1 c d} (hk : k ∈ Kc hL 0)
    (hg : g ∈ Kc hL n) : k * g * k⁻¹ ∈ Kc hL n := by
  have hk' := mem_Kc_zero.1 hk
  change k.val * g.val * star k.val - 1 ∈ deep n L
  have e : k.val * star k.val = 1 := by rw [mul_star_self, k.norm_eq, sc_one]
  rw [show k.val * g.val * star k.val - 1 = k.val * (g.val - 1) * star k.val by
    rw [mul_sub, sub_mul, mul_one, e]]
  exact deep_mul_mem hL (mul_mem_deep hL hk' hg) (hL.lstar hk')

theorem exists_deep_le {M : Submodule (Ov v) (Q (Kv v) c d)} (hL : IsLat L) (hM : IsLat M) :
    ∃ n, deep n L ≤ M := by
  obtain ⟨r, hr, h⟩ := hM.exists_smul_le hL.fg
  obtain ⟨n, hn⟩ := exists_pi_pow_le (v := v) (norm_pos_iff.2 hr)
  exact ⟨n, (scale_mono_norm hr hn L).trans h⟩

/-- Every element of `G_v` commensurates the filtration. -/
theorem exists_conj_Kc {hL : IsOrder L} (g : SL1 c d) :
    ∃ m, ∀ n, ∀ h ∈ Kc hL (m + n), g * h * g⁻¹ ∈ Kc hL n := by
  obtain ⟨r, hr, h1⟩ := hL.full g.val
  obtain ⟨s, hs, h2⟩ := hL.full (star g.val)
  set p := algebraMap (Ov v) (Kv v) r
  set q := algebraMap (Ov v) (Kv v) s
  obtain ⟨m, hm⟩ := exists_pi_pow_le (v := v) (norm_pos_iff.2 (mul_ne_zero hr hs))
  refine ⟨m, fun n h hh => ?_⟩
  have e : g.val * star g.val = 1 := by rw [mul_star_self, g.norm_eq, sc_one]
  change g.val * h.val * star g.val - 1 ∈ deep n L
  rw [show g.val * h.val * star g.val - 1 = g.val * (h.val - 1) * star g.val by
    rw [mul_sub, sub_mul, mul_one, e]]
  obtain ⟨z, hz, ez⟩ := hh
  have h3 : (p * q) • (g.val * z * star g.val) ∈ L := by
    have := hL.mul_mem (hL.mul_mem h1 hz) h2
    rwa [smul_mul_assoc, smul_mul_smul_comm] at this
  have h5 : pi v ^ (m + n) • (g.val * z * star g.val) ∈ deep n L := by
    rw [pow_add, mul_comm, mul_smul]
    refine smul_mem_scale _ ?_
    have := lsmul (c := pi v ^ m / (p * q)) (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.2 (mul_ne_zero hr hs))).2 hm) h3
    rwa [smul_smul, div_mul_cancel₀ _ (mul_ne_zero hr hs)] at this
  rwa [← ez, smulLin_apply, mul_smul_comm, smul_mul_assoc]

end Deep

/-! ### Global levels -/

theorem IsLat.ismul {L : GMod a b} (hL : IsLat L) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) :
    IsLat (I • L) := by
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨hL.fg.of_le smul_le_right, fun x => ?_⟩
  obtain ⟨r, hr, h⟩ := hL.full x
  refine ⟨t * r, by rw [map_mul]; exact mul_ne_zero (int_ne_zero ht0) hr, ?_⟩
  rw [map_mul, mul_smul, ← rsmul t]; exact smul_mem_smul ht h

theorem comp_ismul (v : FP Fc) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) (L : GMod a b) :
    comp v (I • L) = deep (expo v I) (comp v L) := by
  refine le_antisymm (comp_le fun x hx => ?_) (scale_le fun y hy => ?_)
  · refine smul_induction_on hx (fun r hr z hz => ?_) fun _ _ h h' => by
      rw [map_add]; exact add_mem h h'
    rw [qemb_smul]
    refine scale_mono_norm (pi_pow_ne v _) ?_ _ (smul_mem_scale _ (mem_comp hz))
    rw [norm_pow]; exact norm_int_le_pi_pow_iff.2 (le_pow_expo v I hr)
  · obtain ⟨r, hr, hr0, e⟩ := exists_gen v hI
    have : emb v (r : Fc) • y ∈ comp v (I • L) := by
      refine comp_mono v (L := scale (r : Fc) L)
        (scale_le fun z hz => by rw [← gsmul]; exact smul_mem_smul hr hz) ?_
      rw [comp_scale]; exact smul_mem_scale _ hy
    have := lsmul (c := pi v ^ expo v I / emb v r) (by
      rw [norm_div, e, div_self (norm_ne_zero_iff.2 (pi_pow_ne v _))]) this
    rwa [smul_smul, div_mul_cancel₀ _ (emb_int_ne_zero v hr0)] at this

/-- `O_W` is cut out by the local conditions outside `W`. -/
theorem inOS_iff {W : Set (FP Fc)} {L : GMod a b} (hL : IsLat L) {x : Q Fc a b} :
    InOS L W x ↔ ∀ v ∉ W, qemb v x ∈ comp v L := by
  rw [inOS_iff_locz hL]; exact forall₂_congr fun v _ => (qemb_mem_comp hL).symm

theorem inIOS_iff {W : Set (FP Fc)} {L : GMod a b} (hL : IsLat L) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥)
    {x : Q Fc a b} : InIOS L W I x ↔ ∀ v ∉ W, qemb v x ∈ deep (expo v I) (comp v L) := by
  simp only [← comp_ismul _ hI]; exact inOS_iff (hL.ismul hI)

theorem mem_iff_comp {L : GMod a b} (hL : IsLat L) {x : Q Fc a b} :
    x ∈ L ↔ ∀ v, qemb v x ∈ comp v L :=
  ⟨fun h _ => mem_comp h, fun h => mem_of_forall_locz fun v => (qemb_mem_comp hL).1 (h v)⟩

theorem inOS_star {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) {x : Q Fc a b}
    (hx : InOS O W x) : InOS O W (star x) := by
  have hO' := isOrder_iff.1 hO
  rw [inOS_iff hO'.toIsLat] at hx ⊢
  intro v hv; rw [qmap_star]; exact (hO'.isOrder_comp v).lstar (hx v hv)

/-- The embedding `G(k) → G_v`. -/
abbrev gemb (v : FP Fc) : SL1 a b →* SL1 (emb v a) (emb v b) := SL1.map (emb v)

theorem mem_gammaW_iff {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) {g : SL1 a b} :
    g ∈ gammaW hO W ↔ InOS O W g.val := ⟨And.left, fun h => ⟨h, inOS_star hO h⟩⟩

theorem mem_gammaW_iff_comp {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) {g : SL1 a b} :
    g ∈ gammaW hO W ↔ ∀ v ∉ W, gemb v g ∈ Kc ((isOrder_iff.1 hO).isOrder_comp v) 0 := by
  rw [mem_gammaW_iff, inOS_iff (isOrder_iff.1 hO).toIsLat]
  exact forall₂_congr fun v _ => (mem_Kc_zero (g := gemb v g)).symm

theorem mem_congW_iff {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) {I : Ideal (OInt Fc)}
    (hI : I ≠ ⊥) {g : gammaW hO W} :
    g ∈ congW hO W I ↔ ∀ v ∉ W, gemb v g.1 ∈ Kc ((isOrder_iff.1 hO).isOrder_comp v) (expo v I) := by
  change InIOS O W I _ ↔ _
  rw [inIOS_iff (isOrder_iff.1 hO).toIsLat hI]
  simp only [mem_Kc, sl1_val_map, map_sub, map_one]

/-- A global element lies in almost every local order. -/
theorem IsLat.finite_notMem {L : GMod a b} (hL : IsLat L) (x : Q Fc a b) :
    {v : FP Fc | qemb v x ∉ comp v L}.Finite := by
  obtain ⟨r, hr, h⟩ := hL.full x
  refine (finite_mem (ne_zero_of_map hr)).subset fun v hv => by_contra fun h' => hv ?_
  exact (qemb_mem_comp hL).2 ⟨r, h', by rwa [rsmul r]⟩

theorem InOS.mono {W W' : Set (FP Fc)} {L : GMod a b} (h : W ⊆ W') {x : Q Fc a b}
    (hx : InOS L W x) : InOS L W' x :=
  let ⟨s, hs, hx⟩ := hx; ⟨s, ⟨hs.1, fun v hv => h (hs.2 v hv)⟩, hx⟩

theorem mem_of_inOS {W : Set (FP Fc)} {L : GMod a b} (hL : IsLat L) {x : Q Fc a b} :
    x ∈ L ↔ InOS L W x ∧ ∀ v ∈ W, qemb v x ∈ comp v L := by
  rw [mem_iff_comp hL, inOS_iff hL]
  exact ⟨fun h => ⟨fun v _ => h v, fun v _ => h v⟩, fun ⟨h1, h2⟩ v => by
    by_cases hv : v ∈ W; exacts [h2 v hv, h1 v hv]⟩

/-- Norm and trace of elements of `O_W` are `W`-integers. -/
theorem inOS_integral {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) {x : Q Fc a b}
    (hx : InOS O W x) : nrd x ∈ W.integer Fc ∧ trd x ∈ W.integer Fc := by
  have hO' := isOrder_iff.1 hO
  have key : ∀ v ∉ W, ‖emb v (nrd x)‖ ≤ 1 ∧ ‖emb v (trd x)‖ ≤ 1 := fun v hv => by
    have := (hO'.isOrder_comp v).integral ((inOS_iff hO'.toIsLat).1 hx v hv)
    rwa [nrd_qmap, trd_qmap] at this
  exact ⟨fun v hv => (norm_emb_le_iff v _).1 (key v hv).1,
    fun v hv => (norm_emb_le_iff v _).1 (key v hv).2⟩

end KernelCore.Algebra

end
