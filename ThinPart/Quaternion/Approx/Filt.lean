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

-- Copied from an earlier Lean development on quaternion groups from the same proof search.

public import ThinPart.Quaternion.Approx.Weak
public import ThinPart.Quaternion.Approx.Fill

@[expose] public section

set_option linter.all false

/-!
# The filtration of `SL₁(D)` modulo powers of a natural number `M` on a finite set of places
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace GapTheory.QF.Approx

open NumberField IsDedekindDomain
open GapTheory.QF.Algebra (Q sc coord ofCoord coord_smul coord_ofCoord Bd bd_zero exists_bd nadd_le_of
  nsub_le_of nmul_le emb pi norm_pi_pos norm_pi_lt qinv mul_star_self sc_mul mul_sc sc_smul
  norm_eq_of_sub_lt)

variable {k : Type} [Field k] [NumberField k]

/-! ### Powers in a quadratic subalgebra -/

section Pow

variable {F : Type} [CommRing F] {a b : F}

/-- Coordinates of `(c + X) ^ n` when `X² = δ`. -/
def pw (c δ : F) : ℕ → F × F
  | 0 => (1, 0)
  | n + 1 => (c * (pw c δ n).1 + δ * (pw c δ n).2, (pw c δ n).1 + c * (pw c δ n).2)

theorem pow_eq_pw {x : Q F a b} (hx : x.re = 0) (c : F) (n : ℕ) :
    (sc c + x) ^ n = sc (pw c (bil x x) n).1 + (pw c (bil x x) n).2 • x := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    rw [pow_succ', ih, pw]
    generalize pw c (bil x x) n = p
    ext <;> simp [bil, hx] <;> ring

theorem pure_sc_add {x : Q F a b} (hx : x.re = 0) (c : F) : pure (sc c + x) = x := by
  ext <;> simp [hx]

theorem pure_pow (x : Q F a b) (n : ℕ) :
    pure (x ^ n) = (pw x.re (bil (pure x) (pure x)) n).2 • pure x := by
  have := pow_eq_pw (pure_re x) x.re n
  rw [sc_add_pure] at this
  rw [this, pure_sc_add (by simp)]

end Pow

theorem pw_near {v : Place k} {c δ : k} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : nv v (c - 1) ≤ ε) (hδ : nv v δ ≤ ε) (n : ℕ) :
    nv v ((pw c δ n).1 - 1) ≤ ε ∧ nv v ((pw c δ n).2 - n) ≤ ε := by
  induction n with
  | zero => simp [pw, nv, hε]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [nv, map_sub, map_one, map_natCast] at h1 h2 hc hδ ⊢
    set p := emb v (pw c δ n).1
    set q := emb v (pw c δ n).2
    have hp : ‖p‖ ≤ 1 := by
      simpa using nadd_le_of (h1.trans hε1) (show ‖(1 : Kv v)‖ ≤ 1 by rw [norm_one])
    have hq : ‖q‖ ≤ 1 := by simpa using nadd_le_of (h2.trans hε1) (nv_nat_le v n)
    simp only [pw, map_add, map_mul, Nat.cast_succ]
    constructor
    · rw [show emb v c * p + emb v δ * q - 1 = (emb v c - 1) * p + (p - 1) + emb v δ * q by ring]
      exact nadd_le_of (nadd_le_of (by simpa using nmul_le hc hp) h1)
        (by simpa using nmul_le hδ hq)
    · rw [show p + emb v c * q - (n + 1) = (p - 1) + (emb v c - 1) * q + (q - n) by ring]
      exact nadd_le_of (nadd_le_of h1 (by simpa using nmul_le hc hq)) h2

/-! ### The modulus -/

/-- A natural modulus on `V`. -/
structure Mod (V : Finset (Place k)) where
  M : ℕ
  pos : 0 < M
  lt : ∀ v ∈ V, ‖(M : Kv v)‖ < 1
  two : ∀ v ∈ V, ‖(M : Kv v)‖ ≤ ‖(2 : Kv v)‖

def absN (v : Place k) : ℕ := Ideal.absNorm v.asIdeal

theorem absN_pos (v : Place k) : 0 < absN v :=
  Nat.pos_of_ne_zero (by simpa [absN, Ideal.absNorm_eq_zero_iff] using v.ne_bot)

theorem absN_lt (v : Place k) : ‖(absN v : Kv v)‖ < 1 :=
  (nv_nat_lt_iff v _).2 (Ideal.absNorm_mem _)

theorem norm_nat_le_of_dvd (v : Place k) {m n : ℕ} (h : m ∣ n) :
    ‖(n : Kv v)‖ ≤ ‖(m : Kv v)‖ := by
  obtain ⟨e, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nv_nat_le v e)

def Mod.mk' (V : Finset (Place k)) : Mod V where
  M := 2 * ∏ v ∈ V, absN v
  pos := Nat.mul_pos two_pos (Finset.prod_pos fun v _ => absN_pos v)
  lt v hv := (norm_nat_le_of_dvd v (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) 2)).trans_lt
    (absN_lt v)
  two v _ := by simpa using norm_nat_le_of_dvd v (dvd_mul_right 2 (∏ v ∈ V, absN v))

namespace Mod

variable {V : Finset (Place k)} (μ : Mod V)

/-- The radius of level `r`. -/
def t (r : ℕ) (v : Place k) : ℝ := ‖(μ.M : Kv v)‖ ^ r

theorem M_ne : (μ.M : k) ≠ 0 := Nat.cast_ne_zero.2 μ.pos.ne'
theorem npos (v : Place k) : 0 < ‖(μ.M : Kv v)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 μ.pos.ne')
theorem t_pos (r : ℕ) (v : Place k) : 0 < μ.t r v := pow_pos (μ.npos v) r
theorem t_le_one (r : ℕ) (v : Place k) : μ.t r v ≤ 1 := pow_le_one₀ (norm_nonneg _) (nv_nat_le v _)
theorem t_anti (v : Place k) : Antitone (μ.t · v) := pow_right_anti₀ (norm_nonneg _) (nv_nat_le v _)
theorem t_add (r s : ℕ) (v : Place k) : μ.t (r + s) v = μ.t r v * μ.t s v := pow_add _ _ _
theorem t_zero (v : Place k) : μ.t 0 v = 1 := pow_zero _
theorem nv_pow (r : ℕ) (v : Place k) : nv v ((μ.M : k) ^ r) = μ.t r v := by simp [nv, t]

theorem exists_t_le (f : Place k → ℝ) (hf : ∀ v ∈ V, 0 < f v) :
    ∃ r, ∀ v ∈ V, μ.t r v ≤ f v :=
  exists_common V (fun v r => μ.t r v ≤ f v) (fun v _ _ h h' => (μ.t_anti v h).trans h')
    fun v hv => (exists_pow_lt_of_lt_one (hf v hv) (μ.lt v hv)).imp fun _ h => h.le

/-- A common positive radius below level `r`. -/
theorem exists_le_t (r : ℕ) : ∃ s > 0, ∀ v ∈ V, s ≤ μ.t r v :=
  exists_pos_le V (μ.t r) fun v _ => μ.t_pos r v

/-- `u` is a unit on `V`. -/
def IsU (V : Finset (Place k)) (u : k) : Prop := ∀ v ∈ V, nv v u = 1

/-- Raising a deep element to `M ^ j` scales its pure part by `M ^ j` times a unit. -/
theorem exists_deepen {c δ : k} (hc : ∀ v ∈ V, nv v (c - 1) ≤ μ.t 2 v)
    (hδ : ∀ v ∈ V, nv v δ ≤ μ.t 2 v) (hV : V.Nonempty) (j : ℕ) :
    ∃ (n : ℕ) (u : k), 0 < n ∧ IsU V u ∧ u ≠ 0 ∧
      ∀ {a b : k} (x : Q k a b), x.re = 0 → bil x x = δ →
        pure ((sc c + x) ^ n) = ((μ.M : k) ^ j * u) • x := by
  induction j generalizing c δ with
  | zero => exact ⟨1, 1, one_pos, fun v _ => by simp [nv], one_ne_zero, fun x hx _ => by
      rw [pow_one, pure_sc_add hx]; simp⟩
  | succ j ih =>
    set p := pw c δ μ.M
    have hp := fun v hv => pw_near (μ.t_pos 2 v).le (μ.t_le_one 2 v) (hc v hv) (hδ v hv) μ.M
    have hq : ∀ v ∈ V, nv v p.2 = ‖(μ.M : Kv v)‖ := fun v hv => by
      have h := (hp v hv).2
      simp only [nv, map_sub, map_natCast] at h ⊢
      refine norm_eq_of_sub_lt (h.trans_lt ?_)
      rw [t, pow_two]; exact mul_lt_of_lt_one_left (μ.npos v) (μ.lt v hv)
    have hq0 : p.2 ≠ 0 := fun h => by
      obtain ⟨v, hv⟩ := hV
      have := hq v hv
      rw [h] at this; simp only [nv, map_zero, norm_zero] at this
      exact (μ.npos v).ne this
    have hδ' : ∀ v ∈ V, nv v (p.2 * (p.2 * δ)) ≤ μ.t 2 v := fun v hv => by
      rw [nv_mul, nv_mul, hq v hv]
      have h1 := nv_nat_le v μ.M
      have h0 : 0 ≤ nv v δ := norm_nonneg _
      calc _ ≤ 1 * (1 * nv v δ) := by gcongr
        _ ≤ _ := by rw [one_mul, one_mul]; exact hδ v hv
    obtain ⟨n, u, hn, hu, hu0, h⟩ := ih (fun v hv => (hp v hv).1) hδ'
    refine ⟨μ.M * n, p.2 / μ.M * u, Nat.mul_pos μ.pos hn, fun v hv => ?_,
      mul_ne_zero (div_ne_zero hq0 μ.M_ne) hu0, fun x hx hxδ => ?_⟩
    · rw [nv_mul, hu v hv, mul_one]
      have := hq v hv
      simp only [nv, map_div₀, map_natCast, norm_div] at this ⊢
      rw [this, div_self (μ.npos v).ne']
    · rw [pow_mul, pow_eq_pw hx, hxδ, h _ (by simp [hx]) (by rw [bil_smul_left, bil_smul_right,
        hxδ]), smul_smul]
      congr 1
      have := μ.M_ne
      field_simp; ring

end Mod

namespace Ctx

variable {X : Ctx k} {V : Finset (Place k)}

theorem nrd_eq_re (g : X.G) : g.val.re ^ 2 - bil (pure g.val) (pure g.val) = 1 := by
  rw [← g.norm_eq]; simp [nrd, bil]; ring

theorem at_bil {v : Place k} {t : ℝ} {x : X.D} (hx : At v t x) :
    nv v (bil x x) ≤ t * t := by
  have := (At.pure hx).nrd
  rw [nrd_of_re (pure_re x)] at this
  simp only [nv, map_neg, norm_neg] at this; exact this

theorem re_sub_one (g : X.G) : (g.val - 1).re = g.val.re - 1 := by simp

theorem sub_one_eq (g : X.G) : g.val - 1 = sc (g.val.re - 1) + pure g.val := by ext <;> simp

theorem pure_sub_one (g : X.G) : pure (g.val - 1) = pure g.val := by ext <;> simp

/-- The real part of a deep element is as close to `1` as its pure part is to `0`. -/
theorem re_near (μ : Mod V) {v : Place k} (hv : v ∈ V) {g : X.G} {r : ℕ} (hr : 1 ≤ r)
    (h0 : At v (μ.t 2 v) (g.val - 1)) (h : At v (μ.t r v) (pure g.val)) :
    At v (μ.t r v) (g.val - 1) := by
  rw [sub_one_eq]
  refine (at_sc ?_).add h
  have h1 := h0.re
  have h2 : nv v (bil (pure g.val) (pure g.val)) ≤ _ := at_bil h

  rw [re_sub_one] at h1
  have h3 : (g.val.re - 1) * (g.val.re + 1) = bil (pure g.val) (pure g.val) := by
    linear_combination nrd_eq_re g
  rw [← h3] at h2
  simp only [nv, map_sub, map_add, map_mul, map_one, norm_mul] at h1 h2 ⊢
  have hM := μ.npos v
  have hlt : μ.t 2 v < ‖(2 : Kv v)‖ := by
    rw [Mod.t, pow_two]
    exact (mul_lt_of_lt_one_left hM (μ.lt v hv)).trans_le (μ.two v hv)
  have h4 : ‖emb v g.val.re + 1‖ = ‖(2 : Kv v)‖ := norm_eq_of_sub_lt (by
    rw [show emb v g.val.re + 1 - 2 = emb v g.val.re - 1 by ring]; exact h1.trans_lt hlt)
  rw [h4] at h2
  refine le_of_mul_le_mul_right (h2.trans ?_) (hM.trans_le (μ.two v hv))
  refine mul_le_mul_of_nonneg_left ((μ.t_anti v hr).trans ?_) (μ.t_pos r v).le
  simpa [Mod.t] using μ.two v hv

variable (X) in
/-- Elements congruent to `1` modulo `M ^ r` on `V`. -/
def Fv (μ : Mod V) (r : ℕ) : Subgroup X.G where
  carrier := {g | ∀ v ∈ V, X.toLoc v g ∈ cong (X.ia v) (X.ib v) (μ.t r v) (μ.t_pos r v).le}
  one_mem' v _ := by rw [map_one]; exact one_mem _
  mul_mem' ha hb v hv := by rw [map_mul]; exact mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := by rw [map_inv]; exact inv_mem (ha v hv)

theorem mem_F {μ : Mod V} {r : ℕ} {g : X.G} :
    g ∈ X.Fv μ r ↔ ∀ v ∈ V, At v (μ.t r v) (g.val - 1) :=
  ⟨fun h v hv => by unfold At; rw [map_sub, map_one]; exact (h v hv).2,
    fun h v hv => mem_cong_of_le (μ.t_le_one r v) (by
      have := h v hv; unfold At at this; rwa [map_sub, map_one] at this)⟩

variable (X) in
/-- Pure quaternions divisible by `M ^ r` on `V`. -/
def Lv (μ : Mod V) (r : ℕ) : AddSubgroup X.D where
  carrier := {y | y.re = 0 ∧ ∀ v ∈ V, At v (μ.t r v) y}
  zero_mem' := ⟨rfl, fun v _ => at_zero (μ.t_pos r v).le⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], fun v hv => (ha.2 v hv).add (hb.2 v hv)⟩
  neg_mem' ha := ⟨by simp [ha.1], fun v hv => (ha.2 v hv).neg⟩

theorem mem_L {μ : Mod V} {r : ℕ} {y : X.D} :
    y ∈ X.Lv μ r ↔ y.re = 0 ∧ ∀ v ∈ V, At v (μ.t r v) y := Iff.rfl

theorem nsmul_eq (n : ℕ) (y : X.D) : n • y = (n : k) • y := (Nat.cast_smul_eq_nsmul k n y).symm

theorem smul_mem_L_iff (μ : Mod V) (r j : ℕ) (y : X.D) :
    ((μ.M : k) ^ j) • y ∈ X.Lv μ (r + j) ↔ y ∈ X.Lv μ r := by
  have h0 : (μ.M : k) ^ j ≠ 0 := pow_ne_zero _ μ.M_ne
  rw [mem_L, mem_L]
  refine and_congr (by simp [μ.M_ne]) (forall₂_congr fun v _ => ?_)
  rw [μ.t_add, mul_comm, ← μ.nv_pow, at_smul_iff h0]

theorem unit_smul_mem_L_iff (μ : Mod V) (r : ℕ) {u : k} (hu : Mod.IsU V u) (hu0 : u ≠ 0)
    (y : X.D) : u • y ∈ X.Lv μ r ↔ y ∈ X.Lv μ r := by
  rw [mem_L, mem_L]
  refine and_congr (by simp [hu0]) (forall₂_congr fun v hv => ?_)
  have := at_smul_iff (v := v) (t := μ.t r v) (x := y) hu0
  rwa [hu v hv, one_mul] at this

theorem pure_mul_err (x y : X.D) : pure (x * y) - (pure x + pure y) =
    (x.re - 1) • pure y + (y.re - 1) • pure x + pure (pure x * pure y) := by
  ext <;> simp <;> ring

variable (X) in
/-- The filtration. -/
def filt (μ : Mod V) : Filt X.G X.D where
  m := μ.M
  r0 := 2
  κ := 0
  F := X.Fv μ
  L := X.Lv μ
  vec g := pure g.val
  F_anti r s h g hg v hv := cong_mono (μ.t_anti v h) (hg v hv)
  L_anti r s h y hy := ⟨hy.1, fun v hv => (hy.2 v hv).mono (μ.t_anti v h)⟩
  smul_mem r y hy := by
    rw [nsmul_eq, ← pow_one (μ.M : k)]; exact (smul_mem_L_iff μ r 1 y).2 hy
  div r y hy := by
    refine ⟨(μ.M : k)⁻¹ • y, (smul_mem_L_iff μ r 1 _).1 ?_, ?_⟩
    · rwa [pow_one, smul_inv_smul₀ μ.M_ne]
    · rw [nsmul_eq, smul_inv_smul₀ μ.M_ne]
  vec_mem r g _ hg := ⟨rfl, fun v hv => pure_sub_one g ▸ (mem_F.1 hg v hv).pure⟩
  mem_F r g hg hy := by
    rcases le_or_gt r 2 with h | h
    · exact fun v hv => cong_mono (μ.t_anti v h) (hg v hv)
    · exact mem_F.2 fun v hv => re_near μ hv (by omega) (mem_F.1 hg v hv) (hy.2 v hv)
  vec_one := pure_one
  vec_inv g := pure_star g.val
  vec_mul r s g h _ hs hg hh := by
    refine ⟨by simp, fun v hv => ?_⟩
    have hg' := mem_F.1 hg v hv
    have hh' := mem_F.1 hh v hv
    have pg : At v (μ.t r v) (pure g.val) := pure_sub_one g ▸ hg'.pure
    have ph : At v (μ.t r v) (pure h.val) := pure_sub_one h ▸ hh'.pure
    have rg := hg'.re
    have rh := hh'.re
    rw [re_sub_one] at rg rh
    have hle : μ.t r v * μ.t r v ≤ μ.t s v := by
      rw [← μ.t_add]; exact μ.t_anti v (by omega)
    change At v _ (pure (g.val * h.val) - (pure g.val + pure h.val))
    rw [pure_mul_err]
    have h0 := (μ.t_pos r v).le
    exact ((((ph.smul _).mono (mul_le_mul_of_nonneg_right rg h0)).add
      ((pg.smul _).mono (mul_le_mul_of_nonneg_right rh h0))).add (pg.mul ph).pure).mono hle

end Ctx

end GapTheory.QF.Approx

end
