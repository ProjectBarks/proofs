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

public import Fried.Full.Assemble.Limit

/-! Proposition 9.3: an integral datum for given roots. -/

@[expose] public section


set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Fried.Full.Assemble

open Finset Filter Topology
open Fried.Core.Build (val_add)

noncomputable section

/-! ### From counts to a datum -/

/-- All four terms at each shift of `S`. -/
def full (S : Finset ℤ) : Finset Term := univ ×ˢ univ ×ˢ S

lemma mem_full {S : Finset ℤ} {c : Term} : c ∈ full S ↔ c.2.2 ∈ S := by simp [full]

/-- The shifts occurring in `C`. -/
def shifts (C : Finset Term) : Finset ℤ := C.image (·.2.2)

lemma mem_shifts {C : Finset Term} {c : Term} (h : c ∈ C) : c.2.2 ∈ shifts C :=
  mem_image_of_mem _ h

/-- A reserve of `2` on every term sharing a shift with `C`. It makes every such shift usable
whatever `C` the descent chooses. -/
def reserve (C : Finset Term) : Term →₀ ℤ :=
  Finsupp.onFinset (full (shifts C)) (fun c => if c.2.2 ∈ shifts C then 2 else 0)
    fun c hc => mem_full.2 (by by_contra h; simp [h] at hc)

lemma reserve_apply (C : Finset Term) (c : Term) :
    reserve C c = if c.2.2 ∈ shifts C then 2 else 0 := rfl

variable (R : Roots)

lemma val_eq_sum {V : Type} [AddCommGroup V] (G : Term → V) (f : Term →₀ ℤ) (S : Finset ℤ)
    (hS : ∀ c, f c ≠ 0 → c.2.2 ∈ S) :
    val G f = ∑ i, ∑ j, ∑ l ∈ S, f (i, j, l) • G (i, j, l) := by
  rw [val, Finsupp.sum_of_support_subset f (s := full S) (fun c hc => mem_full.2
    (hS c (Finsupp.mem_support_iff.1 hc))) _ (by simp)]
  simp [full, sum_product]

lemma G_X (p : Bool → R.E) (i j r : Bool) (l : ℤ) (θ : R.Θ) :
    R.G p (i, j, l) ((false, r), θ) = if i = r then R.b θ ^ l * p j θ else 0 := by
  cases i <;> cases r <;> simp [Roots.G, Roots.gen, Roots.pw]

lemma G_Y (p : Bool → R.E) (i j r : Bool) (l : ℤ) (θ : R.Θ) :
    R.G p (i, j, l) ((true, r), θ) = if j = r then (R.b θ)⁻¹ ^ l * p i θ else 0 := by
  cases j <;> cases r <;> simp [Roots.G, Roots.gen, Roots.pw, Roots.ι, R.hiv]

/-- An exact representation of the target, evaluated at `μ`, gives a datum solving (1). -/
lemma datum_of {p : Bool → R.E} (hp : ∀ i, p i ∈ R.O) (hpos : ∀ i, 0 < (p i R.o).re)
    (f : Term →₀ ℤ) (S : Finset ℤ) (m : ℕ) (h0 : (0 : ℤ) ∈ S) (h1 : (1 : ℤ) ∈ S)
    (h2 : ∀ i j, ∀ l ∈ S, 2 ≤ f (i, j, l)) (hS : ∀ c, f c ≠ 0 → c.2.2 ∈ S)
    (hm : ∀ l ∈ S, |l| < (m : ℤ)) (hf : val (R.G p) f = R.T p m) :
    ∃ (d : Datum) (m : ℕ) (p : Bool → ℝ), d.Below m ∧ (∀ i, 0 < p i) ∧ d.Solves R.μ m p := by
  let pr : Bool → ℝ := fun i => (p i R.o).re
  have hpr : ∀ i, (pr i : ℂ) = p i R.o := fun i => real_o R (sym_of_mem R (hp i))
  let d : Datum := ⟨S, fun i j l => (f (i, j, l)).toNat, h0, h1, fun i j l hl => by
    have := h2 i j l hl; omega⟩
  have hn : ∀ i j, ∀ l ∈ S, (((f (i, j, l)).toNat : ℕ) : ℂ) = f (i, j, l) := fun i j l hl => by
    have : ((f (i, j, l)).toNat : ℤ) = f (i, j, l) := Int.toNat_of_nonneg (by linarith [h2 i j l hl])
    exact_mod_cast this
  rw [val_eq_sum _ f S hS] at hf
  refine ⟨d, m, pr, hm, hpos, ?_, ?_⟩
  · ext r
    apply Complex.ofReal_injective
    have h := congrFun hf ((false, r), R.o)
    simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, G_X, T_apply, R.ho,
      mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
    change ((∑ j, (∑ l ∈ S, ((f (r, j, l)).toNat : ℝ) * R.μ ^ l) * pr j : ℝ) : ℂ) =
      (((R.μ ^ m + (R.μ ^ m)⁻¹) * pr r : ℝ) : ℂ)
    push_cast
    simp only [hpr, ← h, sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l hl => ?_
    rw [hn r j l hl, mul_assoc]
  · ext r
    apply Complex.ofReal_injective
    have h := congrFun hf ((true, r), R.o)
    simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, G_Y, T_apply, R.ho,
      mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
    change ((∑ i, (∑ l ∈ S, ((f (i, r, l)).toNat : ℝ) * R.μ⁻¹ ^ l) * pr i : ℝ) : ℂ) =
      (((R.μ ^ m + (R.μ ^ m)⁻¹) * pr r : ℝ) : ℂ)
    push_cast
    simp only [hpr, ← h, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l hl => ?_
    rw [hn i r l hl, mul_assoc]

/-! ### Scales -/

lemma term_abs_le {t : ℕ} (ht : Fintype.card R.Θ ≤ t) (τ : R.I) : |(R.term t τ).2.2| ≤ t := by
  have := τ.2.2.1.2
  unfold Roots.term
  dsimp only
  split_ifs <;> rw [abs_le] <;> omega

lemma term_shift (t : ℕ) (τ : R.I) (i j : Bool) :
    R.term t (i, j, τ.2.2) = (i, j, (R.term t τ).2.2) := rfl

/-- The gap between the top scale and `m`. -/
def extra (C : Finset Term) : ℕ := C.sup (·.2.2.natAbs) + 1

lemma lt_extra {C : Finset Term} {l : ℤ} (hl : l ∈ shifts C) : |l| < extra C := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hl
  have : c.2.2.natAbs ≤ C.sup (·.2.2.natAbs) := le_sup (f := fun c : Term => c.2.2.natAbs) hc
  unfold extra
  rw [Int.abs_eq_natAbs]
  omega

/-! ### The two lattice facts used -/

lemma W_G (p : Bool → R.E) (c : Term) : R.W p (R.G p c) := by
  obtain ⟨i, j, l⟩ := c
  rw [W_iff]
  ext θ
  cases i <;> cases j <;>
    simp [gap, Roots.G, Roots.gen, Roots.X, Roots.Y, Roots.ι, Roots.pw, iv_iv] <;> ring

lemma W_val (p : Bool → R.E) (f : Term →₀ ℤ) : R.W p (val (R.G p) f) := by
  rw [W_iff]
  exact val_induct _ (P := fun Z => gap R p Z = 0) (map_zero _)
    (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c k => by rw [map_zsmul, (W_iff R p _).1 (W_G R p c), smul_zero]) f

lemma lat_T (p : Bool → R.E) (m : ℕ) : Lat (R.G p) (R.T p m) := by
  have g : ∀ i (l : ℤ), Lat (R.G p) (R.G p (i, i, l)) := fun i l => Fried.Core.Build.lat_gen _ _
  have := Fried.Core.Build.Lat.add (Fried.Core.Build.Lat.add (g true m) (g true (-m)))
    (Fried.Core.Build.Lat.add (g false m) (g false (-m)))
  suffices e : R.T p m = R.G p (true, true, m) + R.G p (true, true, -m) +
      (R.G p (false, false, m) + R.G p (false, false, -m)) by rw [e]; exact this
  ext ⟨⟨s, r⟩, θ⟩
  cases s <;> cases r <;> simp [Roots.T, Roots.G, Roots.gen, ι_pw] <;> ring

/-! ### Assembly -/

/-- Proposition 9.3. -/
theorem integral_of (hSpan : Contract.Span) (hUnif : Contract.Uniform)
    (hChoose : Contract.Choose) (hDesc : Contract.Descent) : Contract.Integral := by
  intro R hR
  obtain ⟨p, ν, δ, hpO, hν, hδ, hadm, hpos, hch⟩ := hChoose R hR
  have hW := W_val R p
  have hT := lat_T R p
  obtain ⟨⟨C₁, β, hβ, hclose⟩, hph, hcpt, -⟩ := hSpan R _ (adm_qq R hν hadm) (symQ_qq R ν hpO)
  obtain ⟨t₀, κ, ϱ, ht₀, hκ, hϱ, hU⟩ := hUnif R _ (adm_qq R hν hadm) (symQ_qq R ν hpO)
  have hcard := two_le_card R
  have hμ := μ_pos R
  have hlat : ∀ t {Z}, Lat (R.G p) Z → R.W (qq R ν p) (Nh R ν t Z) ∧ Sym R.σ (Nh R ν t Z) := by
    rintro t _ ⟨f, rfl⟩
    exact ⟨W_N R t (hW f), sym_N R hpO ν t ⟨f, rfl⟩⟩
  have hcol : ∀ t τ, R.W (qq R ν p) (R.Lt (qq R ν p) t τ) ∧ Sym R.σ (R.Lt (qq R ν p) t τ) :=
    fun t τ => Nh_G R ν p t τ ▸ hlat t (Fried.Core.Build.lat_gen _ _)
  let T' : Finset Term → ℕ → R.V := fun C k =>
    R.T p (k + t₀ + (k + extra C)) - val (R.G p) (reserve C)
  have hT' : ∀ C k, Lat (R.G p) (T' C k) := fun C k => lat_sub (hT _) ⟨_, rfl⟩
  let req : Finset Term := full {0, 1}
  obtain ⟨C, Q, hreq, hQ⟩ := hDesc Term R.I R.J R.V (R.G p) (fun k => Nh R ν (k + t₀))
    (fun k => R.term (k + t₀)) R.μ κ ϱ R.hμ.le hκ hϱ
    (fun k Z => by rw [Nat.add_right_comm]; exact N_up R ν _ Z)
    (fun k Z => by rw [Nat.add_right_comm]; exact N_down R ν _ Z)
    (fun k τ => by dsimp only; rw [Nh_G]; exact (hU _ (Nat.le_add_left _ _)).1 τ)
    (fun k Z hZ => by
      dsimp only; rw [Lt_eq]; exact (hU _ (Nat.le_add_left _ _)).2 _ (hlat _ hZ).1 (hlat _ hZ).2)
    (finite_lat R hR hpO hν _) req T' (fun C k => R.μ ^ (k + extra C)) (δ / 2) hT'
    (fun _ _ => by positivity)
    (fun C => by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 R.hμ
      have h2 := tendsto_pow_const_div_const_pow_of_one_lt 0 R.hμ
      have := (h1.add h2).div_const (R.μ ^ extra C)
      simp only [add_zero, zero_div] at this
      refine this.congr fun q => ?_
      simp only [pow_one, pow_zero, pow_add]; ring)
    (by positivity)
    (fun C => by
      simp only [Lt_eq]
      exact eventually_pos R hδ hκ (tend_close R hβ hclose) hph hcpt hch (fun t ht => (hU t ht).2)
        hcol t₀ _ (fun k => ⟨W_smul R (hlat _ (hT' C k)).1 _, sym_smul (hlat _ (hT' C k)).2 _⟩)
        (tend_T_sub R ν p t₀ (extra C) _))
  obtain ⟨f, hf, hfC, hfcol, hfs⟩ := hQ Q le_rfl
  let S : Finset ℤ := shifts C ∪ (range (Q + 1) ×ˢ (univ : Finset R.I)).image
    fun kτ => (R.term (kτ.1 + t₀) kτ.2).2.2
  have hmemS : ∀ l, l ∈ S ↔ l ∈ shifts C ∨ ∃ k ≤ Q, ∃ τ, (R.term (k + t₀) τ).2.2 = l := by
    intro l; simp [S]
  have hnn : ∀ c, 0 ≤ f c := fun c => by
    by_contra h
    rcases hfs c (by omega) with hc | ⟨k, hk, τ, rfl⟩
    · linarith [hfC c hc]
    · linarith [hfcol k hk τ]
  have hreqS : ∀ l ∈ ({0, 1} : Finset ℤ), l ∈ S := fun l hl =>
    (hmemS l).2 (Or.inl (mem_shifts (c := (false, false, l)) (hreq (mem_full.2 hl))))
  refine datum_of R hpO hpos (f + reserve C) S (Q + t₀ + (Q + extra C)) (hreqS 0 (by simp))
    (hreqS 1 (by simp)) (fun i j l hl => ?_) (fun c hc => ?_) (fun l hl => ?_) ?_
  · rw [Finsupp.add_apply, reserve_apply]
    have := hnn (i, j, l)
    dsimp only
    split_ifs with h
    · linarith
    · obtain ⟨k, hk, τ, rfl⟩ := ((hmemS l).1 hl).resolve_left h
      have := hfcol k hk (i, j, τ.2.2)
      rw [term_shift] at this
      linarith
  · rw [Finsupp.add_apply, reserve_apply] at hc
    rw [hmemS]
    split_ifs at hc with h
    · exact Or.inl h
    · rcases hfs c (by simpa using hc) with h' | ⟨k, hk, τ, rfl⟩
      · exact absurd (mem_shifts h') h
      · exact Or.inr ⟨k, hk, τ, rfl⟩
  · rcases (hmemS l).1 hl with h | ⟨k, hk, τ, rfl⟩
    · have := lt_extra h; push_cast; omega
    · have := term_abs_le R (t := k + t₀) (by omega) τ
      have : 0 < extra C := Nat.succ_pos _
      push_cast at this ⊢; omega
  · rw [show val (R.G p) (f + reserve C) = val (R.G p) f + val (R.G p) (reserve C) from
      val_add _ _ _, hf]
    exact sub_add_cancel _ _

end

end Fried.Full.Assemble
