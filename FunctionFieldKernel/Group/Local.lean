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

public import FunctionFieldKernel.Group.LocGlob
public import FunctionFieldKernel.Algebra.Integral

/-!
# The local orders of a `Setup`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open NumberField IsDedekindDomain

noncomputable section

section

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc} {O : Submodule (OInt Fc) (Quat a b)}
  {v : Place Fc}

theorem mul_mem_cpl (hO : IsOrder O) {x y : Qv a b v} (hx : x ∈ cpl O v) (hy : y ∈ cpl O v) :
    x * y ∈ cpl O v := by
  refine cpl_ind (P := fun x => x * y ∈ cpl O v) (by simp) (fun x z hx hz => ?_)
    (fun c hc x hx => ?_) (fun x hx => ?_) hx
  · rw [add_mul]; exact add_mem hx hz
  · rw [smul_mul_assoc]; exact smul_mem_cpl hc hx
  · refine cpl_ind (P := fun y => lv v x * y ∈ cpl O v) (by simp) (fun y z hy hz => ?_)
      (fun c hc y hy => ?_) (fun y hy => ?_) hy
    · rw [mul_add]; exact add_mem hy hz
    · rw [mul_smul_comm]; exact smul_mem_cpl hc hy
    · rw [← map_mul]; exact lv_mem_cpl (hO.mul_mem _ hx _ hy)

theorem one_mem_cpl (hO : IsOrder O) : (1 : Qv a b v) ∈ cpl O v := by
  rw [← map_one (lv v)]; exact lv_mem_cpl hO.one_mem

theorem star_mem_cpl (hO : IsOrder O) {x : Qv a b v} (hx : x ∈ cpl O v) : star x ∈ cpl O v := by
  obtain ⟨R, hR⟩ := (isLat_of_isOrder hO).bdd v
  have h := (KernelCore.Algebra.integral_of_bounded (S := (cpl O v : Set (Qv a b v))) (C := R)
    (fun y hy i => (norm_le_pi_norm (co y) i).trans (hR y hy))
    (fun _ h1 _ h2 => mul_mem_cpl hO h1 h2) hx).2
  rw [KernelCore.Algebra.star_eq_sub]
  refine sub_mem ?_ hx
  have := smul_mem_cpl h (one_mem_cpl (v := v) hO)
  rwa [_root_.Algebra.smul_def, mul_one] at this

/-- The completion of an order as a subring. -/
def cplRing (hO : IsOrder O) (v : Place Fc) : Subring (Qv a b v) where
  carrier := cpl O v
  mul_mem' := mul_mem_cpl hO
  one_mem' := one_mem_cpl hO
  add_mem' := add_mem
  zero_mem' := zero_mem _
  neg_mem' := neg_mem

/-- The uniformizer in `k_v`. -/
abbrev uv (v : Place Fc) : Kv v := algebraMap (OInt Fc) (Kv v) (unif v)

/-- The uniformizer in `O_v`. -/
def uo (v : Place Fc) : Ov v := ov (uv v) (norm_unif_lt_one v).le

theorem maximalIdeal_ov (v : Place Fc) :
    IsLocalRing.maximalIdeal (Ov v) = Ideal.span {uo v} := by
  ext x
  rw [Ideal.mem_span_singleton]
  refine (Valuation.mem_maximalIdeal_iff (Kv v) Valued.v).trans ?_
  constructor
  · intro h
    have h1 : ‖(x : Kv v)‖ ≤ ‖uv v‖ := by
      rw [Valued.toNormedField.norm_le_iff, valued_algebraMap, intValuation_unif,
        ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
      simpa using h
    have hp : 0 < ‖uv v‖ := norm_pos_iff.2 (unif_ne_zero v)
    refine ⟨ov ((x : Kv v) / uv v) (by rw [norm_div, div_le_one hp]; exact h1), ?_⟩
    exact Subtype.ext (mul_div_cancel₀ _ (unif_ne_zero v)).symm
  · rintro ⟨y, rfl⟩
    change Valued.v (uv v * (y : Kv v)) < 1
    rw [← Valued.toNormedField.norm_lt_one_iff, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_ov y)).trans_lt (norm_unif_lt_one v)

theorem norm_uv_pow_le (v : Place Fc) (n : ℕ) : ‖uv v ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_unif_lt_one v).le

theorem uv_pow_ne (v : Place Fc) (n : ℕ) : uv v ^ n ≠ 0 := pow_ne_zero _ (unif_ne_zero v)

theorem absorb_cpl (hM : IsLat O) (x : Qv a b v) : ∃ c : Kv v, c ≠ 0 ∧ c • x ∈ cpl O v := by
  obtain ⟨r, hr, h⟩ := hM.nbhd v
  have hB : 0 < ‖co x‖ + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hB) (norm_unif_lt_one v)
  refine ⟨uv v ^ n, uv_pow_ne v n, h _ ?_⟩
  rw [show co (uv v ^ n • x) = uv v ^ n • co x from map_smul _ _ _, norm_smul, norm_pow]
  rw [lt_div_iff₀ hB] at hn
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans hn.le

/-- The inclusion of `SL₁` into the algebra. -/
def slVal {R : Type} [CommRing R] (a b : R) : SL1 a b →* Quat a b where
  toFun := SL1.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem isClosed_sl (v : Place Fc) :
    IsClosed (Set.range fun g : SL1 (algebraMap Fc (Kv v) a) (algebraMap Fc (Kv v) b) =>
      co g.val) := by
  have : (Set.range fun g : SL1 (algebraMap Fc (Kv v) a) (algebraMap Fc (Kv v) b) => co g.val) =
      {c | nrd (ofCo c : Qv a b v) = 1} := by
    ext c
    constructor
    · rintro ⟨g, rfl⟩
      change nrd (ofCo (co g.val)) = 1
      rw [ofCo_co]; exact g.norm_eq
    · intro h
      exact ⟨⟨ofCo c, h⟩, co_ofCo c⟩
  rw [this]
  refine isClosed_eq ?_ continuous_const
  change Continuous fun c : Fin 4 → Kv v => c 0 ^ 2 - algebraMap Fc (Kv v) a * c 1 ^ 2 -
    algebraMap Fc (Kv v) b * c 2 ^ 2 + algebraMap Fc (Kv v) a * algebraMap Fc (Kv v) b * c 3 ^ 2
  fun_prop

/-- The local order at `v`. -/
def locOrd (hO : IsOrder O) (v : Place Fc) :
    LocOrd (Kv v) (Qv a b v) (SL1 (algebraMap Fc (Kv v) a) (algebraMap Fc (Kv v) b)) where
  val := slVal _ _
  inj _ _ h := SL1.ext h
  O := cplRing hO v
  smul_mem _ hc _ hx := smul_mem_cpl hc hx
  inv_mem' _ h := star_mem_cpl hO h
  absorb := absorb_cpl (isLat_of_isOrder hO)
  coord := QuaternionAlgebra.linearEquivTuple _ 0 _
  bdd := (isLat_of_isOrder hO).bdd v
  nbhd := (isLat_of_isOrder hO).nbhd v
  closed := isClosed_sl v
  compact := isCompact_closedBall_Kvv v 0

theorem mem_locOrd (hO : IsOrder O) {x : Qv a b v} : x ∈ (locOrd hO v).O ↔ x ∈ cpl O v :=
  Iff.rfl

theorem in_gen_iff (hO : IsOrder O) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) {x : Qv a b v} :
    (locOrd hO v).In (gen v I) x ↔ x ∈ cpl (I • O) v := (mem_cpl_smul hI).symm

theorem mem_span_smul {R A : Type} [CommRing R] [AddCommGroup A] [Module R A] {r : R}
    {N : Submodule R A} {x : A} : x ∈ (Ideal.span {r}) • N ↔ ∃ y ∈ N, r • y = x := by
  refine ⟨fun h => ?_, fun ⟨y, hy, e⟩ => e ▸ Submodule.smul_mem_smul
    (Ideal.mem_span_singleton_self r) hy⟩
  induction h using Submodule.smul_induction_on' with
  | smul s hs y hy =>
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    exact ⟨t • y, N.smul_mem t hy, by rw [smul_smul, mul_comm]⟩
  | add x _ y _ hx hy =>
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨_, add_mem hx' hy', smul_add _ _ _⟩

theorem coe_uo_pow (v : Place Fc) (n : ℕ) : ((uo v ^ n : Ov v) : Kv v) = uv v ^ n := by
  push_cast; rfl

theorem mem_pow_smul (hO : IsOrder O) (n : ℕ) {x : Qv a b v} :
    x ∈ (IsLocalRing.maximalIdeal (Ov v) ^ n) • cpl O v ↔ (locOrd hO v).In (uv v ^ n) x := by
  rw [maximalIdeal_ov, Ideal.span_singleton_pow, mem_span_smul]
  simp only [vsm, coe_uo_pow]
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩⟩

end

/-! ### The local congruence subgroups of a setup -/

variable (Z : Setup)

/-- `K_v(n)`. -/
def Kloc (v : Place Z.k) (n : ℕ) : Subgroup (Z.Gv v) := (locOrd Z.isOrder v).K (uv v ^ n)

variable {Z}

theorem mem_Kloc {v : Place Z.k} {n : ℕ} {g : Z.Gv v} : g ∈ Kloc Z v n ↔ Z.InK v n g := by
  have h : Z.InK v n g ↔ (locOrd Z.isOrder v).In (uv v ^ n) (g.val - 1) := mem_pow_smul _ n
  rw [h]
  refine ⟨And.right, fun H => ⟨?_, H⟩⟩
  have := add_mem (H.mem (norm_uv_pow_le v n)) (one_mem _)
  rwa [sub_add_cancel] at this

theorem inK_iff_gen {v : Place Z.k} {I : Ideal (OInt Z.k)} (hI : I ≠ ⊥) {g : Z.Gv v} :
    g ∈ (locOrd Z.isOrder v).K (gen v I) ↔ Z.InK v (expo v I) g := by
  rw [← mem_Kloc, ← ordI_eq v hI]; rfl

theorem Kloc_zero (v : Place Z.k) : Kloc Z v 0 = (locOrd Z.isOrder v).K 1 := by
  rw [Kloc, pow_zero]

theorem inK_zero {v : Place Z.k} {g : Z.Gv v} : Z.InK v 0 g ↔ g.val ∈ Z.Ocomp v := by
  rw [← mem_Kloc, Kloc_zero]; exact LocOrd.mem_K_one

theorem inK_mono {v : Place Z.k} {m n : ℕ} (h : m ≤ n) {g : Z.Gv v} (hg : Z.InK v n g) :
    Z.InK v m g :=
  mem_Kloc.1 (LocOrd.K_mono (uv_pow_ne v m) (by
    rw [norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) (norm_unif_lt_one v).le h) (mem_Kloc.2 hg))

theorem conj_inK {v : Place Z.k} {n : ℕ} {g h : Z.Gv v} (hg : Z.InK v 0 g) (hh : Z.InK v n h) :
    Z.InK v n (g * h * g⁻¹) := by
  rw [← mem_Kloc, Kloc_zero] at hg
  exact mem_Kloc.1 (LocOrd.conj_mem_K hg (mem_Kloc.2 hh))

end

end KernelCore.Group
