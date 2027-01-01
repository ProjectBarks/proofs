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

public import CubicKernel.Base
public import CubicKernel.Metaplectic.Fld

@[expose] public section

/-!
# The norm-one torus of a cyclic cubic field, read through symbols
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

noncomputable section

namespace CubicKernel.Layers.NC

open WithZero IsDedekindDomain NumberField CubicKernel.Defs CubicKernel.Core CubicKernel.Arith
open CubicKernel.Core.BN (Pl vl Abv Sm Nr Cyc3 Spl)
open Kum (ordv LocPow)

/-! ### Algebra of the pairing -/

section Alg

variable {F : Type} [Field F] {n : ℕ}

/-- `x_{i+1} / x_i`. -/
def rt3 (x : Fin 3 → Fˣ) (i : Fin 3) : Fˣ := x (i + 1) / x i

/-- `x_i³ / (x₀ x₁ x₂)`. -/
def aa3 (x : Fin 3 → Fˣ) (i : Fin 3) : Fˣ := x i ^ 3 / (x 0 * x 1 * x 2)

theorem Sym.torus {c : Fˣ → Fˣ → ZMod n} (S : Sym c) (x y : Fin 3 → Fˣ) :
    ∑ i, c (rt3 x i) (rt3 y i) = ∑ i, c (aa3 x i) (y i) := by
  simp only [Fin.sum_univ_three, rt3, aa3, S.div_left, S.div_right, S.pow_left, S.mul_left]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl]
  push_cast; ring

theorem aa3_wild (s : Fˣ) : aa3 ![1, s⁻¹, 1] 0 = s := by simp [aa3]

theorem Sym.torus_wild {c : Fˣ → Fˣ → ZMod n} (S : Sym c) (s t : Fˣ) :
    ∑ i, c (aa3 ![1, s⁻¹, 1] i) ((![t, 1, 1] : Fin 3 → Fˣ) i) = c s t := by
  rw [Fin.sum_univ_three, aa3_wild]; simp [S.one_right]

theorem Pw.pow {x : Fˣ} (hx : Pw n x) (k : ℕ) : Pw n (x ^ k) :=
  let ⟨a, ha⟩ := hx; ⟨a ^ k, by rw [← ha, ← pow_mul, ← pow_mul, mul_comm]⟩

/-- `x` and `t` differ by an `n`-th power. -/
def Cl (n : ℕ) (x t : Fˣ) : Prop := Pw n (x / t)

theorem Cl.refl (x : Fˣ) : Cl n x x := by simpa [Cl] using pw_one (n := n) (F := F)
theorem Cl.mul {x t x' t' : Fˣ} (h : Cl n x t) (h' : Cl n x' t') : Cl n (x * x') (t * t') := by
  rw [Cl, mul_div_mul_comm]; exact Pw.mul h h'
theorem Cl.div {x t x' t' : Fˣ} (h : Cl n x t) (h' : Cl n x' t') : Cl n (x / x') (t / t') := by
  rw [Cl, div_div_div_comm]; exact Pw.div h h'
theorem Cl.pow {x t : Fˣ} (h : Cl n x t) (k : ℕ) : Cl n (x ^ k) (t ^ k) := by
  rw [Cl, ← div_pow]; exact Pw.pow h k
theorem Cl.aa {x t : Fin 3 → Fˣ} (h : ∀ i, Cl n (x i) (t i)) (i : Fin 3) :
    Cl n (aa3 x i) (aa3 t i) := ((h i).pow 3).div (((h 0).mul (h 1)).mul (h 2))

end Alg

/-! ### The field -/

namespace CycF

variable (E : CycF)

/-- `σⁱ`. -/
def cj (i : Fin 3) : E.L ≃ₐ[ℚ] E.L := ![1, E.σ, E.σ * E.σ] i

theorem cj_succ (i : Fin 3) (x : E.L) : E.cj (i + 1) x = E.cj i (E.σ x) := by
  fin_cases i
  · rfl
  · rfl
  · exact (E.cyc.cube x).symm

theorem cj_inj : Function.Injective E.cj := fun i j h' => by
  have h1 := E.cyc.ne; have h2 := E.cyc.ne2; have h3 := E.cyc.ne12
  fin_cases i <;> fin_cases j <;> simp_all [cj]

theorem trace_eq (x : E.L) : algebraMap ℚ E.L (Algebra.trace ℚ E.L x) = x + E.σ x + E.σ (E.σ x) := by
  classical
  have := E.cyc.gal
  rw [trace_eq_sum_automorphisms, E.cyc.univ,
    Finset.sum_insert (by simp [E.cyc.ne.symm, E.cyc.ne2.symm]), Finset.sum_pair E.cyc.ne12]
  simp [add_assoc]

/-- `σ` on units. -/
def su : E.Lˣ →* E.Lˣ := Units.map (E.σ : E.L →* E.L)

@[simp] theorem coe_su (x : E.Lˣ) : (E.su x : E.L) = E.σ x := rfl

/-- `σ x / x`. -/
def rt (x : E.Lˣ) : E.Lˣ := E.su x / x

/-- The norm. -/
def nm (x : E.Lˣ) : E.Lˣ := x * E.su x * E.su (E.su x)

/-- `x³ / N(x)`. -/
def aa (x : E.Lˣ) : E.Lˣ := x ^ 3 / E.nm x

theorem norm_rt (x : E.Lˣ) : Algebra.norm ℚ (E.rt x : E.L) = 1 := by
  apply (algebraMap ℚ E.L).injective
  rw [E.cyc.norm, map_one, rt]
  simp only [Units.val_div_eq_div_val, coe_su, map_div₀, E.cyc.cube]
  have h0 := x.ne_zero
  have h1 : E.σ x ≠ 0 := (E.su x).ne_zero
  have h2 : E.σ (E.σ x) ≠ 0 := (E.su (E.su x)).ne_zero
  field_simp

theorem nr_rt {m k : ℕ} (hk : k ≠ 0) {x : E.Lˣ} (h : Nr m k (x : E.L)) : Nr m k (E.rt x : E.L) := by
  rw [rt, Units.val_div_eq_div_val]; exact (h.aut E.σ).div h hk

theorem vl_aut {w : Pl E.L} (h : ¬ Spl ℚ E.L (und ℚ w)) (x : E.L) : vl w (E.σ x) = vl w x :=
  HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul E.σ
    (E.cyc.mem_stab h w E.σ).symm x

theorem vl_rt {w : Pl E.L} (h : ¬ Spl ℚ E.L (und ℚ w)) (x : E.Lˣ) : vl w (E.rt x : E.L) = 1 := by
  rw [rt, Units.val_div_eq_div_val, map_div₀, coe_su, E.vl_aut h,
    div_self (BN.vl_ne_zero w x.ne_zero)]

end CycF

/-! ### Moduli -/

theorem abv_iff_dvd {m : ℕ} {v : Place} : Abv m v ↔ v.prime ∣ m := by
  rw [Abv, vl, ← valued_ratCast, Rat.cast_natCast, ← vdeep_one_iff]
  simpa using vdeep_natCast_iff (v := v) m 1

/-- The product of the primes in `T`. -/
def modOf (T : Finset Place) : ℕ := ∏ v ∈ T, v.prime

theorem modOf_ne (T : Finset Place) : modOf T ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => (prime_prime v).ne_zero

theorem abv_modOf {T : Finset Place} {v : Place} : Abv (modOf T) v ↔ v ∈ T := by
  rw [abv_iff_dvd, modOf, (prime_prime v).prime.dvd_finsetProd_iff]
  exact ⟨fun ⟨w, hw, h⟩ => prime_injective
    ((Nat.prime_dvd_prime_iff_eq (prime_prime v) (prime_prime w)).1 h) ▸ hw,
    fun h => ⟨v, h, dvd_rfl⟩⟩

/-! ### Split places -/

/-- The three embeddings at a split place and the places they induce. -/
structure Sp (E : CycF) (v : Place) where
  φ : Fin 3 → E.L →ₐ[ℚ] Kv v
  w : Fin 3 → Pl E.L
  ind : ∀ i, Ind (φ i) (w i)
  φ_eq : ∀ i x, φ i x = φ 0 (E.cj i x)

theorem nonempty_sp {E : CycF} {v : Place} (h : Spl ℚ E.L v) : Nonempty (Sp E v) := by
  obtain ⟨φ⟩ := h
  choose w hw using fun i : Fin 3 => exists_ind (φ.comp (E.cj i).toAlgHom)
  exact ⟨⟨fun i => φ.comp (E.cj i).toAlgHom, w, hw, fun _ _ => rfl⟩⟩

/-- A fixed splitting. -/
def sp {E : CycF} {v : Place} (h : Spl ℚ E.L v) : Sp E v := (nonempty_sp h).some

namespace Sp

variable {E : CycF} {v : Place} (s : Sp E v) {q : ℕ}

/-- The `i`-th component. -/
def u (i : Fin 3) : E.Lˣ →* (Kv v)ˣ := Units.map (s.φ i : E.L →* Kv v)

@[simp] theorem coe_u (i : Fin 3) (x : E.Lˣ) : (s.u i x : Kv v) = s.φ i x := rfl

theorem u_su (i : Fin 3) (x : E.Lˣ) : s.u i (E.su x) = s.u (i + 1) x :=
  Units.ext (by rw [coe_u, coe_u, s.φ_eq i, s.φ_eq (i + 1), E.cj_succ]; rfl)

theorem u_rt (x : E.Lˣ) : (fun i => s.u i (E.rt x)) = rt3 fun i => s.u i x :=
  funext fun i => by rw [CycF.rt, map_div, u_su]; rfl

theorem u_aa (x : E.Lˣ) : (fun i => s.u i (E.aa x)) = aa3 fun i => s.u i x := by
  funext i
  rw [CycF.aa, CycF.nm, map_div, map_pow, map_mul, map_mul, u_su, u_su, u_su, aa3]
  congr 1
  fin_cases i
  · rfl
  · change s.u 1 x * s.u 2 x * s.u 0 x = _; rw [mul_comm, mul_assoc]
  · change s.u 2 x * s.u 0 x * s.u 1 x = _; rw [mul_assoc, mul_comm]

/-- The local term of the product formula. -/
def term (c : (Kv v)ˣ → (Kv v)ˣ → ZMod q) (x y : E.Lˣ) : ZMod q :=
  ∑ i, c (s.u i (E.aa x)) (s.u i y)

theorem term_cl {c : (Kv v)ˣ → (Kv v)ˣ → ZMod q} (S : Sym c) {x y : E.Lˣ}
    {a b : Fin 3 → (Kv v)ˣ} (hx : ∀ i, Cl q (s.u i x) (a i)) (hy : ∀ i, Cl q (s.u i y) (b i)) :
    s.term c x y = ∑ i, c (aa3 a i) (b i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Cl.aa hx i
  rw [← s.u_aa] at this
  rw [S.cong_left this, S.cong_right _ (hy i)]

theorem und_w (i : Fin 3) : und ℚ (s.w i) = v := (s.ind i).und_eq

theorem ordv_w (i : Fin 3) (x : E.Lˣ) : ordv (s.w i) x = od (s.u i x) := (s.ind i).ordv_eq x

theorem vl_w (i : Fin 3) (x : E.L) : vl (s.w i) x = Valued.v (s.φ i x) := (s.ind i).val x

theorem pw_w (hq : q ≠ 0) (i : Fin 3) (x : E.Lˣ) : LocPow q (s.w i) x ↔ Pw q (s.u i x) := by
  rw [(s.ind i).pow, pw_iff hq]; rfl

theorem w_inj : Function.Injective s.w := fun i j h => by
  refine E.cj_inj (inv_mul_eq_one.1 ((s.ind i).free _ fun x => ?_))
  rw [s.vl_w, s.vl_w, s.φ_eq i, s.φ_eq i, ← AlgEquiv.mul_apply, mul_inv_cancel_left,
      ← s.φ_eq j, ← s.vl_w, ← h, s.vl_w, s.φ_eq i]

theorem abv_w {m : ℕ} (i : Fin 3) : Abv m (s.w i) ↔ Abv m v := by
  rw [← BN.abv_under (K := ℚ) (s.w i)]
  exact Iff.of_eq (congrArg _ (s.und_w i))

theorem orth {c : (Kv v)ˣ → (Kv v)ˣ → ZMod q} (S : Sym c) (hq : q.Prime) (ht : ¬ v.prime ∣ q)
    (i : Fin 3) {a y : E.Lˣ} (h : Orth q (s.w i) a y) : c (s.u i a) (s.u i y) = 0 := by
  rw [Orth, s.pw_w hq.ne_zero, s.pw_w hq.ne_zero, s.ordv_w, s.ordv_w] at h
  rcases h with h | h | ⟨h1, h2⟩
  exacts [S.pw_left h _, S.pw_right _ h, S.zero_of_dvd hq ht h1 h2]

theorem prin_w (i : Fin 3) {x : E.Lˣ} (h : Prin (s.w i) x) :
    VDeep v 1 ((s.u i x : Kv v) - 1) := by
  rw [vdeep_one_iff, coe_u, ← map_one (s.φ i), ← map_sub, ← s.vl_w]; exact h

end Sp

/-- The product formula on the torus of `E`. -/
structure Recip (E : CycF) (q : ℕ) (c : ∀ v : Place, (Kv v)ˣ → (Kv v)ˣ → ZMod q) where
  /-- Places where the torus elements must be deep. -/
  ram : Finset Place
  /-- Further places where the local term at a non-split place may be nonzero. -/
  bad : Finset Place
  k : ℕ
  k_ne : k ≠ 0
  sym : ∀ v, Sym (c v)
  only : ∀ m : ℕ, m ≠ 0 → (∀ v ∈ ram, Abv m v) → ∀ x y : E.Lˣ, Nr m k (x : E.L) →
    Nr m k (y : E.L) → ∀ v (hv : Spl ℚ E.L v), ¬ Abv m v →
    (∀ w ∈ bad, w = v ∨ Abv m w ∨ Spl ℚ E.L w) →

    (∀ w (hw : Spl ℚ E.L w), w ≠ v → ¬ Abv m w → (sp hw).term (c w) x y = 0) →
    (sp hv).term (c v) x y = 0

/-! ### Approximation -/

section Approx

variable {v : Place} {q : ℕ}

/-- A ball around a rational number inside the class of `t`. -/
theorem exists_ball (hq : q ≠ 0) (t : (Kv v)ˣ) : ∃ (r : ℚ) (γ : ℤᵐ⁰), γ ≠ 0 ∧
    ∀ x : (Kv v)ˣ, Valued.v ((x : Kv v) - r) < γ → Cl q x t := by
  obtain ⟨k, hk⟩ := exists_pw_depth v hq
  obtain ⟨r, hr⟩ := exists_rat_near (t : Kv v) (od t + k)
  refine ⟨r, exp (-(od t + k)), exp_ne_zero, fun x hx => hk _ ?_⟩
  have h1 : VDeep v (od t + k) ((x : Kv v) - t) := by
    simpa using VDeep.sub (vdeep_iff.2 hx.le) hr
  rw [← vdeep_mul_of_eq (valued_od t), Units.val_div_eq_div_val, mul_sub, mul_one,
    mul_div_cancel₀ _ t.ne_zero]
  exact h1

variable {E : CycF}

/-- Weak approximation at the components of finitely many split places, deep above `m`. -/
theorem exists_approx_sp {m : ℕ} (hm : m ≠ 0) (k : ℕ) (hq : q ≠ 0) (T : Finset Place)
    (hT : ∀ v ∈ T, Spl ℚ E.L v ∧ ¬ Abv m v) (t : ∀ v, Fin 3 → (Kv v)ˣ) :
    ∃ x : E.Lˣ, Nr m k (x : E.L) ∧ ∀ v (hv : v ∈ T) i, Cl q ((sp (hT v hv).1).u i (x)) (t v i) := by
  classical
  choose r γ hγ hball using fun (v : Place) (i : Fin 3) => exists_ball hq (t v i)
  let I := {v // v ∈ T} × Fin 3
  let W : I → Pl E.L := fun p => (sp (hT p.1 p.1.2).1).w p.2
  have hW : Function.Injective W := by
    rintro ⟨⟨v, hv⟩, i⟩ ⟨⟨v', hv'⟩, j⟩ h
    have e : v = v' := ((sp (hT v hv).1).und_w i).symm.trans
      ((congrArg (und ℚ) h).trans ((sp (hT v' hv').1).und_w j))
    subst e
    rw [show i = j from (sp (hT v hv).1).w_inj h]
  let a : Pl E.L → E.L := Function.extend W (fun p => (r p.1 p.2 : E.L)) fun _ => 1
  let b : Pl E.L → ℤᵐ⁰ := Function.extend W (fun p => γ p.1 p.2) fun w => vl w (m : E.L) ^ k
  obtain ⟨x, hx, -⟩ := TauCeti.GlobalNumberFields.exists_fieldUnit_valuation_sub_lt_and_signHom_eq
    (S := BN.abvSet E.L m ∪ Finset.univ.image W) a b (fun w _ => by
      by_cases h : ∃ p, W p = w
      · obtain ⟨p, rfl⟩ := h; simp only [b, hW.extend_apply]; exact hγ _ _
      · simp only [b, Function.extend_apply' _ _ _ h]
        exact pow_ne_zero _ (BN.vl_natCast_ne_zero w hm)) 1
  refine ⟨x, fun w hw => ?_, fun v hv i => hball v i _ ?_⟩
  · have h : ¬ ∃ p, W p = w := by
      rintro ⟨p, rfl⟩; exact (hT _ p.1.2).2 (((sp _).abv_w p.2).1 hw)
    have := hx w (Finset.mem_union_left _ ((BN.mem_abvSet hm).2 hw))
    simp only [a, b, Function.extend_apply' _ _ _ h] at this
    exact this.le
  · have := hx (W (⟨v, hv⟩, i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    simp only [a, b, hW.extend_apply] at this
    change vl ((sp (hT v hv).1).w i) _ < _ at this
    rwa [Sp.vl_w, map_sub, map_ratCast] at this

end Approx

/-! ### Roots of unity -/

section Mu

variable {v : Place} {q : ℕ}

theorem mu_of_dvd {F : Type} [Field F] {ζ : F} {n : ℕ} (hn : n ≠ 0)
    (h : IsPrimitiveRoot ζ n) (hd : q ∣ n) : ∃ ξ : F, IsPrimitiveRoot ξ q := by
  obtain ⟨d, rfl⟩ := hd
  exact ⟨_, h.pow (Nat.pos_of_ne_zero hn) (mul_comm q d)⟩

theorem exists_mu (hd : q ∣ v.prime - 1) : ∃ ζ : Kv v, IsPrimitiveRoot ζ q := by
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_natCard_residueField_sub_one (Kv v)
  rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm, asIdeal_eq,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one] at hζ
  exact mu_of_dvd (Nat.sub_pos_of_lt (prime_prime v).one_lt).ne' hζ hd

open scoped AdicCompletionExtension in
theorem hasMu_of_und {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {v : Pl K} {w : Pl E} (h : und K w = v)
    (hmu : ∃ ζ : v.adicCompletion K, IsPrimitiveRoot ζ q) : HasMu q w := by
  subst h
  obtain ⟨ζ, hζ⟩ := hmu
  exact ⟨_, hζ.map_of_injective (algebraMap ((und K w).adicCompletion K)
    (w.adicCompletion E)).injective⟩

theorem Sp.hasMu {E : CycF} (s : Sp E v) (i : Fin 3) (hmu : ∃ ζ : Kv v, IsPrimitiveRoot ζ q) :
    HasMu q (s.w i) := hasMu_of_und (s.und_w i) hmu

end Mu

end CubicKernel.Layers.NC

end
