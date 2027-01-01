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

public import QuaternionKernel.Mass.Asymp

/-!
# The numerical core of Proposition 19

For a scale `S = Sz(T, j)` growing exponentially with `T`, a family of at least
`c₉ X / (log X)^p` members with `X ≍ S / c²`, each non-discarded member contributing
`κ / (T^s S²) · √F / (log Q)^q` with `F ≍ S² / c²`, has total mass at least a negative power
of `T`. The cases `n_f = 0` and `Inf = ∅` only change the constants.
-/

@[expose] public section

namespace QuaternionKernel.Mass

open Real Filter Finset

/-- Constants of the count, fixed before the walk length. -/
structure Consts where
  G : Growth
  /-- `S ≤ Kx c² X`. -/
  Kx : ℝ
  /-- `X ≤ Cx S`. -/
  Cx : ℝ
  /-- `S² ≤ Kf c² F`. -/
  Kf : ℝ
  /-- `Q ≤ Cq S²`. -/
  Cq : ℝ
  /-- `c ≤ Kc T^k`. -/
  Kc : ℝ
  k : ℕ
  c₉ : ℝ
  κ : ℝ
  /-- Number of members that may be discarded. -/
  r : ℕ
  /-- Exponents of `log X`, `log Q` and of `T` in the density. -/
  p : ℕ
  q : ℕ
  s : ℕ
  Kx_pos : 0 < Kx
  Cx_pos : 0 < Cx
  Kf_pos : 0 < Kf
  Cq_pos : 0 < Cq
  Kc_pos : 0 < Kc
  c₉_pos : 0 < c₉
  κ_pos : 0 < κ

/-- The data of one instance of the count. -/
structure Instance (K : Consts) (T : ℕ) (ι : Type*) where
  S : ℝ
  c : ℝ
  X : ℝ
  Q : ℝ
  Z : Finset ι
  bad : ι → Prop
  [dec : DecidablePred bad]
  F : ι → ℝ
  m : ι → ℝ
  growth : K.G.Holds T S
  c_pos : 0 < c
  c_le : c ≤ K.Kc * (T : ℝ) ^ K.k
  X_nonneg : 0 ≤ X
  le_X : S ≤ K.Kx * c ^ 2 * X
  X_le : X ≤ K.Cx * S
  one_lt_Q : 1 < Q
  Q_le : Q ≤ K.Cq * S ^ 2
  card_ge : K.c₉ * X / log X ^ K.p ≤ Z.card
  bad_le : (Z.filter bad).card ≤ K.r
  le_F : ∀ z ∈ Z, ¬ bad z → S ^ 2 ≤ K.Kf * c ^ 2 * F z
  le_m : ∀ z ∈ Z, ¬ bad z → K.κ / ((T : ℝ) ^ K.s * S ^ 2) * (√(F z) / log Q ^ K.q) ≤ m z

attribute [instance] Instance.dec

/-- The mass of the members that are kept. -/
noncomputable def Instance.total {K : Consts} {T : ℕ} {ι : Type*} (I : Instance K T ι) : ℝ :=
  ∑ z ∈ I.Z.filter (fun z => ¬ I.bad z), I.m z

/-- The constant bounding logarithms by `L T`. -/
noncomputable def Consts.L (K : Consts) : ℝ := |log K.Cx| + |log K.Cq| + 2 * K.G.B + 1

theorem Consts.L_pos (K : Consts) : 0 < K.L := by
  have := K.G.B_pos; unfold Consts.L; positivity

theorem Consts.log_le_L (K : Consts) {T : ℕ} (hT : 1 ≤ T) {S x C : ℝ} (h : K.G.Holds T S)
    (hC : 0 < C) (hC' : |log C| ≤ |log K.Cx| + |log K.Cq|) (hx : 0 < x) {n : ℕ} (hn : n ≤ 2)
    (hxS : x ≤ C * S ^ n) : log x ≤ K.L * T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hB := K.G.B_pos
  refine (h.log_le hC hx n hxS).trans ?_
  have h1 : log C ≤ (|log K.Cx| + |log K.Cq| + 1) * T := by
    have : 0 ≤ |log K.Cx| + |log K.Cq| + 1 := by positivity
    nlinarith [le_abs_self (log C)]
  have h2 : (n : ℝ) * K.G.B * T ≤ 2 * K.G.B * T := by gcongr
  unfold Consts.L
  linarith

/-- `S ≤ Kx Kc² T^(2k) X`. -/
theorem Consts.le_pow_mul (K : Consts) {T : ℕ} {S c X : ℝ} (hc : 0 ≤ c)
    (hcK : c ≤ K.Kc * (T : ℝ) ^ K.k) (hX : 0 ≤ X) (h : S ≤ K.Kx * c ^ 2 * X) :
    S ≤ K.Kx * K.Kc ^ 2 * (T : ℝ) ^ (2 * K.k) * X := by
  have := K.Kx_pos
  calc S ≤ K.Kx * c ^ 2 * X := h
    _ ≤ K.Kx * (K.Kc * (T : ℝ) ^ K.k) ^ 2 * X := by gcongr
    _ = _ := by ring

/-- The constant in the number of kept members. -/
noncomputable def Consts.rate (K : Consts) : ℝ := K.c₉ / (2 * K.L ^ K.p)

/-- The constant in the contribution of one member. -/
noncomputable def Consts.unit (K : Consts) : ℝ := K.κ / (√K.Kf * K.L ^ K.q)

theorem Consts.rate_pos (K : Consts) : 0 < K.rate := by
  have := K.c₉_pos; have := K.L_pos; unfold Consts.rate; positivity

theorem Consts.unit_pos (K : Consts) : 0 < K.unit := by
  have := K.κ_pos; have := K.L_pos; have := K.Kf_pos; unfold Consts.unit; positivity

variable {K : Consts} {T : ℕ} {ι : Type*}

theorem Instance.unit_le (I : Instance K T ι) (hT : 1 ≤ T) {z : ι} (hz : z ∈ I.Z)
    (hb : ¬ I.bad z) : K.unit / ((T : ℝ) ^ (K.s + K.q) * I.S * I.c) ≤ I.m z := by
  have hS := I.growth.pos
  have hc := I.c_pos
  have hKf := K.Kf_pos
  have hκ := K.κ_pos
  have hL := K.L_pos
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hF := I.le_F z hz hb
  have hF0 : 0 < I.F z := by
    by_contra h
    have : K.Kf * I.c ^ 2 * I.F z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    nlinarith
  have hs : 0 < √K.Kf := sqrt_pos.2 hKf
  have hsF : I.S / (√K.Kf * I.c) ≤ √(I.F z) := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt hF0.le, sq_sqrt hKf.le]; linarith
  have hlog0 : 0 < log I.Q := log_pos I.one_lt_Q
  have hlog : log I.Q ≤ K.L * T :=
    K.log_le_L hT I.growth K.Cq_pos (by linarith [abs_nonneg (log K.Cx)])
      (by linarith [I.one_lt_Q]) le_rfl I.Q_le
  refine le_trans ?_ (I.le_m z hz hb)
  calc K.unit / ((T : ℝ) ^ (K.s + K.q) * I.S * I.c)
      = K.κ / ((T : ℝ) ^ K.s * I.S ^ 2) * (I.S / (√K.Kf * I.c) / (K.L * T) ^ K.q) := by
        rw [Consts.unit, mul_pow, pow_add]; field_simp
    _ ≤ _ := by gcongr

theorem Instance.rate_le (I : Instance K T ι) (hT : 1 ≤ T) (hX : 1 < I.X)
    (hbig : K.r * (T : ℝ) ^ K.p ≤ K.rate * I.X) :
    K.rate * I.X / (T : ℝ) ^ K.p ≤ (I.Z.filter fun z => ¬ I.bad z).card := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hL := K.L_pos
  have h9 := K.c₉_pos
  have hlog0 : 0 < log I.X := log_pos hX
  have hlog : log I.X ≤ K.L * T :=
    K.log_le_L hT I.growth K.Cx_pos (by linarith [abs_nonneg (log K.Cq)]) (by linarith)
      (n := 1) (by norm_num) (by rw [pow_one]; exact I.X_le)
  have h1 : K.c₉ * I.X / (K.L * T) ^ K.p ≤ I.Z.card :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hlog0.le hlog _)) I.card_ge
  have h2 : (K.r : ℝ) ≤ K.rate * I.X / (T : ℝ) ^ K.p := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : K.c₉ * I.X / (K.L * T) ^ K.p = 2 * (K.rate * I.X / (T : ℝ) ^ K.p) := by
    rw [Consts.rate, mul_pow]; field_simp
  have hsplit := card_filter_add_card_filter_not (s := I.Z) I.bad
  have h4 : I.Z.card ≤ (I.Z.filter fun z => ¬ I.bad z).card + K.r := by
    have := I.bad_le; omega
  have h5 : (I.Z.card : ℝ) ≤ (I.Z.filter fun z => ¬ I.bad z).card + K.r := by exact_mod_cast h4
  linarith

/-- The constant and exponent of the final bound. -/
noncomputable def Consts.τ (K : Consts) : ℝ := K.rate * K.unit / K.Kx / K.Kc ^ 3

def Consts.expo (K : Consts) : ℕ := K.p + (K.s + K.q) + 3 * K.k

theorem Consts.τ_pos (K : Consts) : 0 < K.τ := by
  have := K.rate_pos; have := K.unit_pos; have := K.Kx_pos; have := K.Kc_pos
  unfold Consts.τ; positivity

theorem Instance.total_ge (I : Instance K T ι) (hT : 1 ≤ T) (hX : 1 < I.X)
    (hbig : K.r * (T : ℝ) ^ K.p ≤ K.rate * I.X) : K.τ / (T : ℝ) ^ K.expo ≤ I.total := by
  have hS := I.growth.pos
  have hc := I.c_pos
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have := K.rate_pos; have := K.unit_pos; have := K.Kx_pos; have := K.Kc_pos
  set u := K.unit / ((T : ℝ) ^ (K.s + K.q) * I.S * I.c) with hu
  have hSX : I.S / (K.Kx * I.c ^ 2) ≤ I.X := by
    rw [div_le_iff₀ (by positivity)]; linarith [I.le_X]
  calc K.τ / (T : ℝ) ^ K.expo
      = K.rate * K.unit / K.Kx /
          ((T : ℝ) ^ (K.p + (K.s + K.q)) * (K.Kc * (T : ℝ) ^ K.k) ^ 3) := by
        rw [Consts.τ, Consts.expo, div_div]; congr 1; ring
    _ ≤ K.rate * K.unit / K.Kx / ((T : ℝ) ^ (K.p + (K.s + K.q)) * I.c ^ 3) := by
        gcongr; exact I.c_le
    _ = K.rate * (I.S / (K.Kx * I.c ^ 2)) / (T : ℝ) ^ K.p * u := by
        rw [hu, pow_add]; field_simp
    _ ≤ K.rate * I.X / (T : ℝ) ^ K.p * u := by gcongr
    _ ≤ (I.Z.filter fun z => ¬ I.bad z).card * u := by
        gcongr; exact I.rate_le hT hX hbig
    _ = ∑ _z ∈ I.Z.filter (fun z => ¬ I.bad z), u := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun z hz => by
        obtain ⟨hz, hb⟩ := mem_filter.1 hz
        exact I.unit_le hT hz hb

/-- **Count.** For all large `T`, every instance has total mass at least `τ / T^expo`. -/
theorem Consts.eventually_total (K : Consts) :
    ∀ᶠ T : ℕ in atTop, ∀ {ι : Type*} (I : Instance K T ι),
      K.τ / (T : ℝ) ^ K.expo ≤ I.total := by
  have hr := K.rate_pos
  filter_upwards [eventually_ge_atTop 1,
    K.G.eventually_le (2 + K.r / K.rate) (K.Kx * K.Kc ^ 2) K.p (2 * K.k)] with T hT hX ι I
  have h := hX I.S I.X I.growth (K.le_pow_mul I.c_pos.le I.c_le I.X_nonneg I.le_X) I.X_nonneg
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hp : (1 : ℝ) ≤ (T : ℝ) ^ K.p := one_le_pow₀ hT'
  have h0 : (0 : ℝ) ≤ K.r / K.rate := by positivity
  refine I.total_ge hT (by nlinarith) ?_
  have : K.r / K.rate * (T : ℝ) ^ K.p ≤ I.X := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at this
  linarith

end QuaternionKernel.Mass
