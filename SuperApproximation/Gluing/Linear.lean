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

public import SuperApproximation.Adjoint.Good
public import SuperApproximation.Nori.Orbit

/-!
# Analysis of a homomorphism between products of components over one prime
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox.Gl

open Finset
open Shared (PMat LieModel)
open Calculus (Dp LieLat sc lmul sc_nat sc_sc sc_sub sc_zero')
open Calculus.LieLat (F_le F_trans F_symm F_of_sub sc_mem' lmul_congr lmul_nsmul F_dp2 F_lmul
  lmul_sub linearize_pi)
open Calculus.Ad
open Calculus.Ad.Comp (F_V F_Vq F_dp mk_F not_dp_of_not_F ω_eq e_fix)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {𝔤 : LieModel}

/-- Families of vectors over the components above `p`. -/
abbrev LV (p : ℕ) [Fact p.Prime] (𝔤 : LieModel) : Type := Comp p 𝔤 → PMat p 𝔤.D

variable (Qs : Finset (Comp p 𝔤))

/-- Families of depth `z` supported on `Qs`. -/
def Lat (z : ℤ) (x : LV p 𝔤) : Prop := ∀ κ, x κ ∈ κ.lat.F z ∧ (κ ∉ Qs → x κ = 0)

/-- The group law. -/
def lprod (x y : LV p 𝔤) : LV p 𝔤 := fun κ => _root_.Calculus.lmul (x κ) (y κ)

/-- The action of an element of the envelope. -/
def lact (y : PMat p 𝔤.D) (x : LV p 𝔤) : LV p 𝔤 := fun κ => apq p 𝔤 y (x κ)

variable {Qs} {z z' : ℤ} {x y : LV p 𝔤}

theorem base16 {κ : Comp p 𝔤} (h : 16 ≤ z) : 2 * κ.lat.ω ≤ z := by rw [ω_eq]; exact h

theorem Lat.mono (h : Lat Qs z x) (hz : z' ≤ z) : Lat Qs z' x := fun κ => ⟨F_le (h κ).1 hz, (h κ).2⟩

theorem Lat.zero (z : ℤ) : Lat Qs z 0 := fun _ => ⟨zero_mem _, fun _ => rfl⟩

theorem Lat.nsmul (h : Lat Qs z x) (n : ℕ) : Lat Qs z (n • x) := fun κ =>
  ⟨nsmul_mem (h κ).1 n, fun hk => by simp [(h κ).2 hk]⟩

theorem Lat.prod (hz : 16 ≤ z) (h : Lat Qs z x) (h' : Lat Qs z y) : Lat Qs z (lprod x y) :=
  fun κ => ⟨F_lmul (base16 hz) (h κ).1 (h' κ).1, fun hk => by
    simp only [lprod, (h κ).2 hk, (h' κ).2 hk]; exact Calculus.zero_lmul (Dp.zero 2)⟩

theorem Lat.pow (h : Lat Qs z x) (k : ℕ) : Lat Qs (z + k) ((p ^ k) • x) := fun κ =>
  ⟨by
    change (p ^ k) • x κ ∈ _
    rw [← sc_nat]; exact sc_mem' (h κ).1 (add_comm _ _), fun hk => by simp [(h κ).2 hk]⟩

theorem pow_mem_F {κ : Comp p 𝔤} {v : PMat p 𝔤.D} (k : ℕ) (h : v ∈ κ.lat.F z) :
    (p ^ k) • v ∈ κ.lat.F (z + k) := by
  rw [← sc_nat]; exact sc_mem' h (add_comm _ _)

theorem of_pow_mem_F {κ : Comp p 𝔤} {v : PMat p 𝔤.D} (k : ℕ)
    (h : (p ^ k) • v ∈ κ.lat.F (z + k)) : v ∈ κ.lat.F z := by
  rw [← sc_nat, add_comm] at h; exact Calculus.LieLat.sc_mem_iff.1 h

theorem lprod_nsmul (hz : 16 ≤ z) (h : Lat Qs z x) (n : ℕ) :
    lprod (n • x) x = (n + 1) • x := funext fun κ => by
  simpa [lprod] using lmul_nsmul (F_dp2 (base16 hz) (h κ).1) n 1

/-- A homomorphism from `Lat Qs z` to the component `c` modulo depth `E`. -/
structure LHom (Qs : Finset (Comp p 𝔤)) (c : Comp p 𝔤) (z a E : ℤ)
    (f : LV p 𝔤 → PMat p 𝔤.D) : Prop where
  hz : 16 ≤ z
  ha : 16 ≤ a
  haE : a ≤ E
  mem : ∀ x, Lat Qs z x → f x ∈ c.lat.F a
  mul : ∀ x y, Lat Qs z x → Lat Qs z y → f (lprod x y) - _root_.Calculus.lmul (f x) (f y) ∈ c.lat.F E

namespace LHom
variable {c : Comp p 𝔤} {a E : ℤ} {f : LV p 𝔤 → PMat p 𝔤.D} (H : LHom Qs c z a E f)
include H

theorem zero : f 0 ∈ c.lat.F E := by
  have h := H.mul 0 0 (Lat.zero z) (Lat.zero z)
  have e : lprod (0 : LV p 𝔤) 0 = 0 := by simpa using lprod_nsmul H.hz (Lat.zero (Qs := Qs) z) 0
  rw [e] at h
  have hf0 := H.mem 0 (Lat.zero z)
  have := (Calculus.LieLat.lmul_neg_mem_iff (base16 H.ha) H.haE hf0
    (F_lmul (base16 H.ha) hf0 hf0)).2 (F_symm h)
  have d0 := F_dp2 (base16 H.ha) hf0
  have e2 := Calculus.LieLat.lmul_neg_cancel d0.neg d0
  rw [neg_neg] at e2
  rwa [e2] at this

theorem nsmul (hx : Lat Qs z x) (n : ℕ) : f (n • x) - n • f x ∈ c.lat.F E := by
  induction n with
  | zero => simpa using H.zero
  | succ n ih =>
    have h := H.mul _ _ (hx.nsmul n) hx
    rw [lprod_nsmul H.hz hx] at h
    have := lmul_congr (base16 H.ha) H.haE (nsmul_mem (H.mem x hx) n) (H.mem x hx)
      (H.mem _ (hx.nsmul n)) (H.mem x hx) ih (by simp)
    rw [show _root_.Calculus.lmul (n • f x) (f x) = (n + 1) • f x by
      simpa using lmul_nsmul (F_dp2 (base16 H.ha) (H.mem x hx)) n 1] at this
    exact F_trans h this

theorem pow_mem (hx : Lat Qs z x) (k : ℕ) {s : ℤ} (hs : s + k ≤ E) (h : f x ∈ c.lat.F s) :
    f ((p ^ k) • x) ∈ c.lat.F (s + k) := F_of_sub (F_le (H.nsmul hx _) hs) (pow_mem_F k h)

theorem of_pow_mem (hx : Lat Qs z x) (k : ℕ) {s : ℤ} (hs : s + k ≤ E)
    (h : f ((p ^ k) • x) ∈ c.lat.F (s + k)) : f x ∈ c.lat.F s :=
  of_pow_mem_F k (F_of_sub (F_symm (F_le (H.nsmul hx _) hs)) h)

/-- Either the homomorphism is deep, or its restriction to a deeper lattice has a least
depth and a linearization. -/
theorem classify (k : ℕ) (hk : k + 8 ≤ a + k) (hk' : k + 8 ≤ z + k) (hk1 : 1 ≤ k) {ρ : ℤ}
    (hρ : a ≤ ρ) (hE : ρ + k + k ≤ E) :
    (∀ x, Lat Qs z x → f x ∈ c.lat.F ρ) ∨
      ∃ (s : ℤ) (T : LV p 𝔤 →ₗ[ℚ_[p]] PMat p 𝔤.D) (x₀ : LV p 𝔤),
        a + k ≤ s ∧ s < ρ + k ∧ Lat Qs (z + k) x₀ ∧ T x₀ ∉ c.lat.F (s + 1) ∧
        ∀ x, Lat Qs (z + k) x → T x ∈ c.lat.F s ∧ T x - f x ∈ c.lat.F (s + k) := by
  have ha := H.ha
  have hz := H.hz
  by_cases hdeep : ∀ x, Lat Qs (z + k) x → f x ∈ c.lat.F (ρ + k)
  · exact Or.inl fun x hx => H.of_pow_mem hx k (by omega) (hdeep _ (hx.pow k))
  right
  have hlow : ∀ x, Lat Qs (z + k) x → f x ∈ c.lat.F (a + k) := fun x hx => by
    have hx' : Lat Qs z fun κ => sc (-k) (x κ) := fun κ =>
      ⟨sc_mem' (hx κ).1 (by omega), fun h => by simp [(hx κ).2 h, sc_zero']⟩
    have e : (p ^ k) • (fun κ => sc (-k) (x κ) : LV p 𝔤) = x := funext fun κ => by
      change (p ^ k) • sc (-k) (x κ) = _
      rw [← sc_nat, Calculus.sc_sc_neg]
    have := H.pow_mem hx' k (by omega) (H.mem _ hx')
    rwa [e] at this
  obtain ⟨s, hs1, -, hs, hs'⟩ := exists_cap (fun s => ∀ x, Lat Qs (z + k) x → f x ∈ c.lat.F s)
    (fun _ _ h h' x hx => F_le (h' x hx) h) hlow (ρ - a).toNat
  have hlt : s < ρ + k := not_le.1 fun h => hdeep fun x hx => F_le (hs x hx) h
  have hx₀ := hs' (by omega)
  push Not at hx₀
  obtain ⟨x₀, hx₀, hx₀'⟩ := hx₀
  let ext : (Qs → PMat p 𝔤.D) → LV p 𝔤 := fun x κ => if h : κ ∈ Qs then x ⟨κ, h⟩ else 0
  have hext : ∀ x : Qs → PMat p 𝔤.D, (∀ κ : Qs, x κ ∈ κ.1.lat.F (z + k)) →
      Lat Qs (z + k) (ext x) := fun x hx κ => by
    by_cases h : κ ∈ Qs
    · exact ⟨by simpa [ext, h] using hx ⟨κ, h⟩, fun h' => absurd h h'⟩
    · exact ⟨by simp [ext, h], fun _ => by simp [ext, h]⟩
  have hz' : 16 ≤ z + k := by omega
  obtain ⟨T, hT⟩ := linearize_pi (M := c.lat) (fun κ : Qs => κ.1.lat) (fun _ => z + k) k
    (fun _ => base16 hz') (base16 (by omega)) (fun _ => by rw [ω_eq]; omega)
    (by rw [ω_eq]; omega) (fun x => f (ext x)) (fun x hx => hs _ (hext x hx))
    fun x y hx hy => by
      have e : ext (fun κ => _root_.Calculus.lmul (x κ) (y κ)) = lprod (ext x) (ext y) := funext fun κ => by
        by_cases h : κ ∈ Qs
        · simp [ext, lprod, h]
        · simp only [ext, lprod, h, dite_false]; exact (Calculus.zero_lmul (Dp.zero 2)).symm
      beta_reduce
      rw [e]
      exact F_le (H.mul _ _ ((hext x hx).mono (by omega)) ((hext y hy).mono (by omega)))
        (by omega)
  let T' : LV p 𝔤 →ₗ[ℚ_[p]] PMat p 𝔤.D := T ∘ₗ LinearMap.funLeft ℚ_[p] _ Subtype.val
  have hT' : ∀ x, Lat Qs (z + k) x → T' x ∈ c.lat.F s ∧ T' x - f x ∈ c.lat.F (s + k) :=
    fun x hx => by
      have e : ext (fun κ => x κ) = x := funext fun κ => by
        by_cases h : κ ∈ Qs
        · simp [ext, h]
        · simp [ext, h, (hx κ).2 h]
      have := hT (fun κ => x κ) fun κ => (hx κ).1
      beta_reduce at this

      rw [e] at this
      exact this
  refine ⟨s, T', x₀, hs1, hlt, hx₀, fun h => hx₀' ?_, hT'⟩
  exact F_of_sub (F_symm (F_le (hT' x₀ hx₀).2 (by omega))) h

end LHom

/-- The action on a family, as a linear map of the acting element. -/
def lactL (x : LV p 𝔤) : PMat p 𝔤.D →ₗ[ℚ_[p]] LV p 𝔤 :=
  LinearMap.pi fun κ => (apB (p := p) (𝔤 := 𝔤)).flip (x κ)

/-- The failure of `T` to commute with the action at `x`. -/
def mism (T : LV p 𝔤 →ₗ[ℚ_[p]] PMat p 𝔤.D) (x : LV p 𝔤) :
    PMat p 𝔤.D →ₗ[ℚ_[p]] PMat p 𝔤.D :=
  (apB (p := p) (𝔤 := 𝔤)).flip (T x) - T ∘ₗ lactL x

theorem mism_apply (T : LV p 𝔤 →ₗ[ℚ_[p]] PMat p 𝔤.D) (x : LV p 𝔤) (y : PMat p 𝔤.D) :
    mism T x y = apq p 𝔤 y (T x) - T (lact y x) := rfl

/-- The idempotent of the target witnesses that `mism` is shallow. -/
theorem mism_wit {c : Comp p 𝔤} (hc : c ∉ Qs) {T : LV p 𝔤 →ₗ[ℚ_[p]] PMat p 𝔤.D} {s : ℤ}
    (hx : Lat Qs z x) (hT : T x ∈ c.lat.F s) (n : ℕ) :
    mism T x (sc n c.e) = sc n (T x) := by
  rw [mism_apply, apq_sc, Comp.apq_e (F_Vq hT), e_fix (F_V hT)]
  have : lact (sc n c.e) x = 0 := funext fun κ => by
    rw [lact, apq_sc, Comp.apq_e (F_Vq (hx κ).1)]
    by_cases h : κ ∈ Qs
    · rw [← e_fix (F_V (hx κ).1), ← mul_assoc, Comp.e_orth (fun e : c = κ => hc (e ▸ h)),
        zero_mul, sc_zero']
      rfl
    · rw [(hx κ).2 h, mul_zero, sc_zero']; rfl
  rw [this, map_zero, sub_zero]

end

end StrongApprox.Gl
