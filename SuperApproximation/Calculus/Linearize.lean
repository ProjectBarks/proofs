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

public import SuperApproximation.Calculus.Window

/-!
# Linearizing homomorphisms

`LieLat.linearize` treats a homomorphism from `exp (p^ζ L')` to `exp (p^s L)` modulo
`exp (p^(s+ℓ) L)`, written in logarithmic coordinates. `LieLat.linearize_pi` treats a source
that is a product over finitely many components. The core `LieLat.linearize_of_basis` works
over any lattice with a group law that is additive to first order.
-/

@[expose] public section

set_option linter.all false

namespace Calculus

open Finset Shared

noncomputable section

variable {p d : ℕ} [hp : Fact p.Prime]

/-- `x - n ∈ p^k ℤ_p` for a natural number `n`. -/
theorem exists_nat_approx (r : ℤ_[p]) (k : ℕ) : ∃ (n : ℕ) (r' : ℤ_[p]), r = n + (p : ℤ_[p]) ^ k * r' := by
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k r)
  exact ⟨r.appr k, r', by rw [← hr']; ring⟩

theorem zsmul_eq (r : ℤ_[p]) (x : PMat p d) : r • x = (r : ℚ_[p]) • x := rfl

theorem Dp.psmul {i : ℤ} {x : PMat p d} (hx : Dp i x) (r : ℤ_[p]) : Dp i (r • x) := by
  rw [zsmul_eq]
  simpa using Dp.smul (j := 0) (by simpa using PadicInt.norm_le_one r) hx

theorem approx_smul {E : Type*} [AddCommGroup E] [Module ℤ_[p] E] (m k : ℕ) (r : ℤ_[p])
    (x : E) : ((m : ℤ_[p]) + (p : ℤ_[p]) ^ k * r) • x = m • x + (p ^ k) • r • x := by
  rw [add_smul, Nat.cast_smul_eq_nsmul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- An additive subgroup of `M_d(ℤ_p)` containing `p^c ℤ_p Λ` is a `ℤ_p`-module. -/
def toLat (Λ : AddSubgroup (PMat p d)) (c : ℕ)
    (hc : ∀ x ∈ Λ, ∀ r : ℤ_[p], sc c (r • x) ∈ Λ) : Submodule ℤ_[p] (PMat p d) where
  carrier := Λ
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r x hx := by
    obtain ⟨n, r', rfl⟩ := exists_nat_approx r c
    rw [approx_smul]
    exact add_mem (nsmul_mem hx n) (sc_nat c (r' • x) ▸ hc x hx r')

/-- Coordinates of integral matrices. -/
def intCoord : (Fin d × Fin d → ℤ_[p]) →ₗ[ℤ_[p]] PMat p d where
  toFun v := Matrix.of fun a b => (v (a, b) : ℚ_[p])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Λ` has a finite basis, and any values in `M_d(ℚ_p)` on it extend to a linear map. -/
def HasLatBasis (d : ℕ) {E : Type*} [AddCommGroup E] [Module ℚ_[p] E] [Module ℤ_[p] E]
    (Λ : Submodule ℤ_[p] E) : Prop :=
  ∃ (n : ℕ) (b : Fin n → E), (∀ k, b k ∈ Λ) ∧
      (∀ x ∈ Λ, ∃ r : Fin n → ℤ_[p], x = ∑ k, r k • b k) ∧
      ∀ v : Fin n → PMat p d, ∃ T : E →ₗ[ℚ_[p]] PMat p d, ∀ k, T (b k) = v k

/-- A `ℤ_p`-submodule of `M_d(ℤ_p)` has a basis, and any values on it extend linearly. -/
theorem exists_lat_basis (Λ : Submodule ℤ_[p] (PMat p d)) (hΛ : ∀ x ∈ Λ, Dp 0 x) :
    HasLatBasis d Λ := by
  let N := Λ.comap (intCoord (p := p) (d := d))
  obtain ⟨n, B⟩ := N.basisOfPid (Pi.basisFun ℤ_[p] (Fin d × Fin d))
  have hinj : Function.Injective (intCoord (p := p) (d := d)) := fun v w h => by
    funext ⟨a, b⟩
    exact PadicInt.coe_inj.1 (congrFun (congrFun h a) b)
  have hli : LinearIndependent ℤ_[p] fun k => intCoord (B k : Fin d × Fin d → ℤ_[p]) :=
    B.linearIndependent.map' (intCoord ∘ₗ N.subtype)
      (LinearMap.ker_eq_bot.2 (hinj.comp Subtype.val_injective))
  have hli' := (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 hli
  refine ⟨n, _, fun k => (B k).2, fun x hx => ?_, fun v => ?_⟩
  · let w : Fin d × Fin d → ℤ_[p] := fun ab => ⟨x ab.1 ab.2, by simpa using hΛ x hx ab.1 ab.2⟩
    have hw : w ∈ N := hx
    refine ⟨fun k => B.repr ⟨w, hw⟩ k, ?_⟩
    have := congrArg (intCoord ∘ₗ N.subtype) (B.sum_repr ⟨w, hw⟩)
    simp only [map_sum, map_smul] at this
    exact this.symm
  · obtain ⟨T, hT⟩ := ((Module.Basis.span hli').constr ℚ_[p] v).exists_extend
    refine ⟨T, fun k => ?_⟩
    have := LinearMap.congr_fun hT (Module.Basis.span hli' k)
    rwa [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.coe_span_apply] at this

namespace LieLat
variable {M : LieLat p d} {x y z x' y' : PMat p d} {a i j s : ℤ}

/-- `p^i L` as a `ℤ_p`-module. -/
def Flat (M : LieLat p d) (i : ℤ) : Submodule ℤ_[p] (PMat p d) :=
  toLat (M.F i) M.c fun _ hx r => mem_F_of_dp (M.V.smul_mem _ (M.V.smul_mem (r : ℚ_[p]) (F_V hx)))
    (((dp_sc (i := M.c)).2 ((F_dp hx).psmul r)).mono (by omega))

theorem mem_Flat : x ∈ M.Flat i ↔ x ∈ M.F i := Iff.rfl

theorem F_psmul (hx : x ∈ M.F i) (r : ℤ_[p]) : r • x ∈ M.F i := (M.Flat i).smul_mem r hx

section Core
variable {E : Type*} [AddCommGroup E] [Module ℚ_[p] E] [Module ℤ_[p] E]
  [IsScalarTower ℤ_[p] ℚ_[p] E] {Λ : Submodule ℤ_[p] E}

/-- Lifting an approximately additive map on a lattice to a linear map. -/
theorem exists_linear_lift (hB : HasLatBasis d Λ) (ℓ : ℕ)
    (f : E → PMat p d) (hf : ∀ x ∈ Λ, f x ∈ M.F s)
    (hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, f (x + y) - (f x + f y) ∈ M.F (s + ℓ))
    (hpow : ∀ x ∈ Λ, f ((p ^ ℓ) • x) ∈ M.F (s + ℓ)) :
    ∃ T : E →ₗ[ℚ_[p]] PMat p d, ∀ x ∈ Λ, T x ∈ M.F s ∧ T x - f x ∈ M.F (s + ℓ) := by
  obtain ⟨n, b, hb, hspan, hext⟩ := hB
  obtain ⟨T, hT⟩ := hext fun k => f (b k)
  have h0 : f 0 ∈ M.F (s + ℓ) := by simpa using hpow 0 (zero_mem _)
  have hn : ∀ x ∈ Λ, ∀ m : ℕ, f (m • x) - m • f x ∈ M.F (s + ℓ) := fun x hx m => by
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul]
      convert add_mem (hadd _ (nsmul_mem hx m) x hx) ih using 1; abel
  have hr : ∀ x ∈ Λ, ∀ r : ℤ_[p], f (r • x) - r • f x ∈ M.F (s + ℓ) := fun x hx r => by
    obtain ⟨m, r', rfl⟩ := exists_nat_approx r ℓ
    have hx' : (p ^ ℓ) • r' • x ∈ Λ := nsmul_mem (Λ.smul_mem r' hx) _
    rw [approx_smul, approx_smul]
    have h1 := hadd _ (nsmul_mem hx m) _ hx'
    have h2 := hpow _ (Λ.smul_mem r' hx)
    have h3 : (p ^ ℓ) • r' • f x ∈ M.F (s + ℓ) := by
      rw [← sc_nat]; exact sc_mem' (F_psmul (hf x hx) r') (by omega)
    convert sub_mem (add_mem (add_mem h1 (hn x hx m)) h2) h3 using 1; abel
  have hsum : ∀ (t : Finset (Fin n)) (g : Fin n → E), (∀ k, g k ∈ Λ) →
      f (∑ k ∈ t, g k) - ∑ k ∈ t, f (g k) ∈ M.F (s + ℓ) := fun t g hg => by
    induction t using Finset.induction_on with
    | empty => simpa using h0
    | insert k t hk ih =>
      rw [sum_insert hk, sum_insert hk]
      convert add_mem (hadd _ (hg k) _ (sum_mem fun k _ => hg k)) ih using 1; abel
  refine ⟨T, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := hspan x hx
  have hTx : T (∑ k, r k • b k) = ∑ k, r k • f (b k) := by
    rw [map_sum]
    exact sum_congr rfl fun k _ => by
      rw [← algebraMap_smul ℚ_[p] (r k), map_smul, hT, algebraMap_smul]
  rw [hTx]
  refine ⟨sum_mem fun k _ => F_psmul (hf _ (hb k)) _, F_symm ?_⟩
  have := sum_mem fun k (_ : k ∈ univ) => hr _ (hb k) (r k)
  rw [sum_sub_distrib] at this
  exact F_trans (hsum univ (fun k => r k • b k) fun k => Λ.smul_mem _ (hb k)) this

end Core

/-! ### Congruences for the group law -/

theorem F_dp2 (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) : Dp 2 x := (F_dp hx).mono (two_le ha)

theorem lmul_neg_cancel (hx : Dp 2 x) (hy : Dp 2 y) : lmul x (lmul (-x) y) = y := by
  rw [← lmul_assoc hx hx.neg hy, lmul_neg hx, zero_lmul hy]

theorem lmul_nsmul (hx : Dp 2 x) (m n : ℕ) : lmul (m • x) (n • x) = (m + n) • x := by
  rw [lmul, ← pexp_pow hx, ← pexp_pow hx, ← pow_add, pexp_pow hx, plog_pexp (hx.nsmul _)]

theorem lmul_congr_right (ha : 2 * M.ω ≤ a) (haj : a ≤ j) (hx : x ∈ M.F a) (hy : y ∈ M.F a)
    (hy' : y' ∈ M.F a) (h : y' - y ∈ M.F j) : lmul x y' - lmul x y ∈ M.F j := by
  have dx := F_dp2 ha hx
  have dy := F_dp2 ha hy
  have dy' := F_dp2 ha hy'
  refine (lmul_neg_mem_iff ha haj (F_lmul ha hx hy) (F_lmul ha hx hy')).1 ?_
  have := lmul_neg_cancel dx.neg dy'
  rw [neg_neg] at this
  rwa [neg_lmul dx dy, lmul_assoc dy.neg dx.neg (dp_lmul le_rfl dx dy'), this,
    lmul_neg_mem_iff ha haj hy hy']

/-- `lmul` respects congruences modulo `p^j L`. -/
theorem lmul_congr (ha : 2 * M.ω ≤ a) (haj : a ≤ j) (hx : x ∈ M.F a) (hy : y ∈ M.F a)
    (hx' : x' ∈ M.F a) (hy' : y' ∈ M.F a) (h1 : x' - x ∈ M.F j) (h2 : y' - y ∈ M.F j) :
    lmul x' y' - lmul x y ∈ M.F j := by
  refine F_trans ?_ (lmul_congr_right ha haj hx hy hy' h2)
  have := lmul_congr_right ha haj (neg_mem hy') (neg_mem hx) (neg_mem hx')
    (by rwa [neg_sub_neg, ← neg_sub, neg_mem_iff])
  rwa [← neg_lmul (F_dp2 ha hx') (F_dp2 ha hy'), ← neg_lmul (F_dp2 ha hx) (F_dp2 ha hy'),
    neg_sub_neg, ← neg_sub, neg_mem_iff] at this

/-- The error `e` with `exp x exp y = exp (x + y) exp e`. -/
def lerr (x y : PMat p d) : PMat p d := lmul (-(x + y)) (lmul x y)

theorem lmul_lerr (hx : Dp 2 x) (hy : Dp 2 y) : lmul (x + y) (lerr x y) = lmul x y :=
  lmul_neg_cancel (hx.add hy) (dp_lmul le_rfl hx hy)

theorem lerr_mem (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) (hy : y ∈ M.F a) :
    lerr x y ∈ M.F (a + a - M.ω) :=
  (lmul_neg_mem_iff ha (by have := M.ω_ge; omega) (add_mem hx hy) (F_lmul ha hx hy)).2
    (lmul_sub ha ha hx hy)

theorem lerr_div {ℓ : ℕ} (ha : 2 * M.ω ≤ a) (hℓ : ℓ + M.ω ≤ a) (hx : x ∈ M.F a)
    (hy : y ∈ M.F a) : sc (-ℓ) (lerr x y) ∈ M.F a :=
  sc_mem' (F_le (lerr_mem ha hx hy) (j := a + ℓ) (by omega)) (by omega)

theorem lmul_lerr_div (ha : 2 * M.ω ≤ a) (hx : x ∈ M.F a) (hy : y ∈ M.F a) (ℓ : ℕ) :
    lmul (x + y) ((p ^ ℓ) • sc (-ℓ) (lerr x y)) = lmul x y := by
  rw [← sc_nat, sc_sc_neg, lmul_lerr (F_dp2 ha hx) (F_dp2 ha hy)]

section Core2
variable {E : Type*} [AddCommGroup E] [Module ℚ_[p] E] [Module ℤ_[p] E]
  [IsScalarTower ℤ_[p] ℚ_[p] E] {Λ : Submodule ℤ_[p] E}

/-- **Linearization, abstract form.** Let `mul` be a law on the lattice `Λ` that is addition
along lines and differs from addition by a right factor in `p^ℓ Λ`. A map `f : Λ → p^s L`
that is a homomorphism modulo `p^(s+ℓ) L` is congruent modulo `p^(s+ℓ) L` to a linear map. -/
theorem linearize_of_basis (hB : HasLatBasis d Λ) (ℓ : ℕ) (hs : 2 * M.ω ≤ s)
    (hℓ : ℓ + M.ω ≤ s) (mul : E → E → E)
    (hpow : ∀ x ∈ Λ, ∀ n : ℕ, mul (n • x) x = (n + 1) • x)
    (herr : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ e ∈ Λ, mul (x + y) ((p ^ ℓ) • e) = mul x y)
    (f : E → PMat p d) (hf : ∀ x ∈ Λ, f x ∈ M.F s)
    (hhom : ∀ x ∈ Λ, ∀ y ∈ Λ, f (mul x y) - lmul (f x) (f y) ∈ M.F (s + ℓ)) :
    ∃ T : E →ₗ[ℚ_[p]] PMat p d, ∀ x ∈ Λ, T x ∈ M.F s ∧ T x - f x ∈ M.F (s + ℓ) := by
  have hle : s ≤ s + ℓ := by omega
  have h00 : mul 0 0 = 0 := by simpa using hpow 0 (zero_mem _) 0
  have hf0 := hf 0 (zero_mem _)
  have h0 : f 0 ∈ M.F (s + ℓ) := by
    have h := hhom 0 (zero_mem _) 0 (zero_mem _)
    rw [h00] at h
    have := (lmul_neg_mem_iff hs hle hf0 (F_lmul hs hf0 hf0)).2 (F_symm h)
    have d0 := F_dp2 hs hf0
    have e := lmul_neg_cancel d0.neg d0
    rw [neg_neg] at e
    rwa [e] at this
  have hn : ∀ x ∈ Λ, ∀ n : ℕ, f (n • x) - n • f x ∈ M.F (s + ℓ) := fun x hx n => by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h := hhom _ (nsmul_mem hx n) x hx
      rw [hpow x hx n] at h
      have := lmul_congr hs hle (nsmul_mem (hf x hx) n) (hf x hx) (hf _ (nsmul_mem hx n))
        (hf x hx) ih (by simp)
      rw [show lmul (n • f x) (f x) = (n + 1) • f x by
        simpa using lmul_nsmul (F_dp2 hs (hf x hx)) n 1] at this
      exact F_trans h this
  have hp : ∀ x ∈ Λ, f ((p ^ ℓ) • x) ∈ M.F (s + ℓ) := fun x hx =>
    F_of_sub (hn x hx _) (by rw [← sc_nat]; exact sc_mem' (hf x hx) (by omega))
  have hsum : ∀ x ∈ Λ, ∀ y ∈ Λ, f (mul x y) - (f x + f y) ∈ M.F (s + ℓ) := fun x hx y hy =>
    F_trans (hhom x hx y hy) (F_le (lmul_sub hs hs (hf x hx) (hf y hy)) (by omega))
  refine exists_linear_lift hB ℓ f hf (fun x hx y hy => ?_) hp
  obtain ⟨e, he, hee⟩ := herr x hx y hy
  have h := hsum _ (add_mem hx hy) _ (nsmul_mem he (p ^ ℓ))
  rw [hee] at h
  convert sub_mem (sub_mem (hsum x hx y hy) h) (hp e he) using 1
  abel

end Core2

/-- **Linearization** for one source lattice. A homomorphism, written in
logarithmic coordinates, from `exp (p^ζ L')` to `exp (p^s L)` modulo `exp (p^(s+ℓ) L)` is
congruent modulo `p^(s+ℓ) L` to a linear map. -/
theorem linearize {M' : LieLat p d} {ζ : ℤ} (ℓ : ℕ) (hζ : 2 * M'.ω ≤ ζ) (hs : 2 * M.ω ≤ s)
    (hℓ' : ℓ + M'.ω ≤ ζ) (hℓ : ℓ + M.ω ≤ s) (f : PMat p d → PMat p d)
    (hf : ∀ x ∈ M'.F ζ, f x ∈ M.F s)
    (hhom : ∀ x ∈ M'.F ζ, ∀ y ∈ M'.F ζ, f (lmul x y) - lmul (f x) (f y) ∈ M.F (s + ℓ)) :
    ∃ T : PMat p d →ₗ[ℚ_[p]] PMat p d,
      ∀ x ∈ M'.F ζ, T x ∈ M.F s ∧ T x - f x ∈ M.F (s + ℓ) := by
  have h2 := two_le hζ
  refine linearize_of_basis (Λ := M'.Flat ζ)
    (exists_lat_basis _ fun x hx => (F_dp (mem_Flat.1 hx)).mono (by omega)) ℓ hs hℓ lmul
    (fun x hx n => ?_) (fun x hx y hy => ?_) f hf hhom
  · simpa using lmul_nsmul (F_dp2 hζ hx) n 1
  · exact ⟨_, mem_Flat.2 (lerr_div hζ hℓ' hx hy), lmul_lerr_div hζ hx hy ℓ⟩

/-! ### Products of components -/

section Pi
variable {K : Type*} [Fintype K]

/-- The product of a family of lattices. -/
def piLat (Λ : K → Submodule ℤ_[p] (PMat p d)) : Submodule ℤ_[p] (K → PMat p d) :=
  Submodule.pi Set.univ Λ

omit [Fintype K] in
theorem mem_piLat {Λ : K → Submodule ℤ_[p] (PMat p d)} {x : K → PMat p d} :
    x ∈ piLat Λ ↔ ∀ k, x k ∈ Λ k := by simp [piLat, Submodule.mem_pi]

theorem hasLatBasis_pi {Λ : K → Submodule ℤ_[p] (PMat p d)} (h : ∀ k, HasLatBasis d (Λ k)) :
    HasLatBasis d (piLat Λ) := by
  classical
  choose n b hb hspan hext using h
  let e := Fintype.equivFin (Σ k, Fin (n k))
  let B : (Σ k, Fin (n k)) → K → PMat p d := fun t => Pi.single t.1 (b t.1 t.2)
  refine ⟨_, fun t => B (e.symm t), fun t => mem_piLat.2 fun k => ?_, fun x hx => ?_,
    fun v => ?_⟩
  · simp only [B]
    by_cases hk : k = (e.symm t).1
    · subst hk; simpa using hb _ _
    · simp [hk]
  · choose r hr using fun k => hspan k (x k) (mem_piLat.1 hx k)
    refine ⟨fun t => r (e.symm t).1 (e.symm t).2, ?_⟩
    rw [e.symm.sum_comp fun t => r t.1 t.2 • B t]
    funext k
    rw [hr k, Finset.sum_apply, Fintype.sum_sigma, sum_eq_single k]
    · simp [B]
    · intro k' _ hk'
      simp [B, hk'.symm]
    · simp
  · choose T hT using fun k => hext k fun l => v (e ⟨k, l⟩)
    refine ⟨∑ k, T k ∘ₗ LinearMap.proj k, fun t => ?_⟩
    obtain ⟨⟨k, l⟩, rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply, B, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [sum_eq_single k]
    · simp [hT]
    · intro k' _ hk'
      simp [hk']
    · simp

/-- **Linearization.** Let `Λ = ∏ k, p^(ζ k) L_k` over finitely many components
above `p`. A homomorphism, written in logarithmic coordinates, from `exp Λ` to `exp (p^s L)`
modulo `exp (p^(s+ℓ) L)` is congruent modulo `p^(s+ℓ) L` to a linear map. -/
theorem linearize_pi (N : K → LieLat p d) (ζ : K → ℤ) (ℓ : ℕ)
    (hζ : ∀ k, 2 * (N k).ω ≤ ζ k) (hs : 2 * M.ω ≤ s)
    (hℓ' : ∀ k, ℓ + (N k).ω ≤ ζ k) (hℓ : ℓ + M.ω ≤ s) (f : (K → PMat p d) → PMat p d)
    (hf : ∀ x, (∀ k, x k ∈ (N k).F (ζ k)) → f x ∈ M.F s)
    (hhom : ∀ x y, (∀ k, x k ∈ (N k).F (ζ k)) → (∀ k, y k ∈ (N k).F (ζ k)) →
      f (fun k => lmul (x k) (y k)) - lmul (f x) (f y) ∈ M.F (s + ℓ)) :
    ∃ T : (K → PMat p d) →ₗ[ℚ_[p]] PMat p d,
      ∀ x, (∀ k, x k ∈ (N k).F (ζ k)) → T x ∈ M.F s ∧ T x - f x ∈ M.F (s + ℓ) := by
  let Λ := piLat fun k => (N k).Flat (ζ k)
  have hΛ : ∀ x, x ∈ Λ ↔ ∀ k, x k ∈ (N k).F (ζ k) := fun _ => mem_piLat
  have hB : HasLatBasis d Λ := hasLatBasis_pi fun k => exists_lat_basis _ fun x hx =>
    (F_dp (mem_Flat.1 hx)).mono (by have := two_le (hζ k); omega)
  obtain ⟨T, hT⟩ := linearize_of_basis hB ℓ hs hℓ (fun x y k => lmul (x k) (y k))
    (fun x hx n => funext fun k => by simpa using lmul_nsmul (F_dp2 (hζ k) ((hΛ x).1 hx k)) n 1)
    (fun x hx y hy => ⟨fun k => sc (-ℓ) (lerr (x k) (y k)),
      (hΛ _).2 fun k => lerr_div (hζ k) (hℓ' k) ((hΛ x).1 hx k) ((hΛ y).1 hy k),
      funext fun k => lmul_lerr_div (hζ k) ((hΛ x).1 hx k) ((hΛ y).1 hy k) ℓ⟩)
    f (fun x hx => hf x ((hΛ x).1 hx)) fun x hx y hy => hhom x y ((hΛ x).1 hx) ((hΛ y).1 hy)
  exact ⟨T, fun x hx => hT x ((hΛ x).2 hx)⟩

end Pi

end LieLat

end

end Calculus
