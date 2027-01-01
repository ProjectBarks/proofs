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

public import QuaternionKernel.TameCover.Powers
public import QuaternionKernel.Squares.Ord
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import TauCeti.NumberTheory.RamificationInertia.NumberField

/-!
# Descent of `KummerPair` along a cyclotomic extension

Places of an extension induced by embeddings into `k_v`, transfer of the property of being
a local `q`-th power along such embeddings, and the behaviour of norms from a Galois
extension.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

noncomputable section

namespace TameCover

open NumberField IsDedekindDomain
open QuaternionKernel.Local
open QuaternionKernel (Kv Place ordv OrdGe resCard)
open QuaternionKernel.Squares (IntAt up intAt_one intAt_zero)
open Inputs (LocPow)

/-! ### Places in an extension -/

section Ext

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [_root_.Algebra K E]

/-- The place below. -/
def und (K : Type) [Field K] [NumberField K] [_root_.Algebra K E] (W : Place E) : Place K :=
  W.under (𝓞 K)

theorem mem_und (W : Place E) (a : 𝓞 K) :
    a ∈ (und K W).asIdeal ↔ algebraMap (𝓞 K) (𝓞 E) a ∈ W.asIdeal := Iff.rfl

theorem natCast_mem_und (W : Place E) (m : ℕ) :
    (m : 𝓞 K) ∈ (und K W).asIdeal ↔ (m : 𝓞 E) ∈ W.asIdeal := by rw [mem_und, map_natCast]

theorem ram_pos (W : Place E) : 0 < W.asIdeal.ramificationIdx (𝓞 K) :=
  Ideal.ramificationIdx_pos (𝓞 K) W.asIdeal

theorem ordv_ext (W : Place E) (x : K) :
    ordv W (algebraMap K E x) = W.asIdeal.ramificationIdx (𝓞 K) * ordv (und K W) x := by
  have : W.asIdeal.LiesOver (und K W).asIdeal := ⟨rfl⟩
  rw [ordv, ordv, ← HeightOneSpectrum.valuation_liesOver E (und K W) W x, WithZero.log_pow]
  simp

theorem val_ext (W : Place E) (x : K) :
    W.valuation E (algebraMap K E x) =
      (und K W).valuation K x ^ W.asIdeal.ramificationIdx (𝓞 K) := by
  have : W.asIdeal.LiesOver (und K W).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver E (und K W) W x).symm

theorem intAt_ext (W : Place E) (x : K) : IntAt W (algebraMap K E x) ↔ IntAt (und K W) x := by
  rw [IntAt, IntAt, val_ext, pow_le_one_iff_of_nonneg zero_le (ram_pos (K := K) W).ne']

theorem val_ext_lt_one (W : Place E) (x : K) :
    W.valuation E (algebraMap K E x) < 1 ↔ (und K W).valuation K x < 1 := by
  rw [val_ext, pow_lt_one_iff_of_nonneg zero_le (ram_pos (K := K) W).ne']

variable (E) in
theorem exists_und_eq (v : Place K) : ∃ W : Place E, und K W = v := by
  obtain ⟨Q, hQ, h⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩,
    HeightOneSpectrum.ext h.over.symm⟩

variable (E) in
/-- The places above a finite set. -/
def above (V : Finset (Place K)) : Finset (Place E) :=
  (V.finite_toSet.biUnion fun v _ =>
    (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)))
      (fun h => v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 E))).1 h)))).toFinset

theorem mem_above {V : Finset (Place K)} {W : Place E} : W ∈ above E V ↔ und K W ∈ V := by
  rw [above, Set.Finite.mem_toFinset]
  simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, h⟩
    have h' := (Ideal.liesOver_iff_dvd_map W.isPrime.ne_top).2 h
    rwa [show und K W = v from HeightOneSpectrum.ext h'.over.symm]
  · intro h
    exact ⟨_, h, (Ideal.liesOver_iff_dvd_map W.isPrime.ne_top).1 ⟨rfl⟩⟩

/-- `q ∤ ord` survives in an extension of degree `< q`. -/
theorem not_dvd_ordv_ext {q : ℕ} (hq : q.Prime) (hE : Module.finrank K E < q) (W : Place E)
    {x : K} (h : ¬ (q : ℤ) ∣ ordv (und K W) x) : ¬ (q : ℤ) ∣ ordv W (algebraMap K E x) := by
  rw [ordv_ext]
  intro hd
  rcases (Nat.prime_iff_prime_int.1 hq).dvd_or_dvd hd with h1 | h1
  · have := Nat.le_of_dvd (ram_pos (K := K) W) (Int.natCast_dvd_natCast.1 h1)
    have := Ideal.ramificationIdx_le_finrank_of_numberField (K := K) W.asIdeal
    omega
  · exact h h1

end Ext

/-! ### Congruences modulo a fixed element -/

section Cong

variable {E : Type} [Field E] [NumberField E] (W : Place E)

theorem intAt_inv {x : E} (h : ¬ W.valuation E x < 1) : IntAt W x⁻¹ := by
  rw [IntAt, map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 h)

/-- `x ≡ 1 mod D` at `W`. -/
def Cong1 (D x : E) : Prop := IntAt W ((x - 1) / D)

variable {W} {D : E}

theorem cong1_one : Cong1 W D 1 := by simpa [Cong1] using intAt_zero W

theorem Cong1.mul (hD : D ≠ 0) (hDi : IntAt W D) {x y : E} (hx : Cong1 W D x)
    (hy : Cong1 W D y) : Cong1 W D (x * y) := by
  have : (x * y - 1) / D = (x - 1) / D + (y - 1) / D + D * ((x - 1) / D * ((y - 1) / D)) := by
    field_simp; ring
  rw [Cong1, this]
  exact (IntAt.add W hx hy).add W (hDi.mul W (IntAt.mul W hx hy))

theorem cong1_prod {ι : Type} (hD : D ≠ 0) (hDi : IntAt W D) (s : Finset ι) (f : ι → E)
    (h : ∀ i ∈ s, Cong1 W D (f i)) : Cong1 W D (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Cong1 W D) (fun _ _ => Cong1.mul hD hDi) cong1_one h

theorem Cong1.not_lt (hD : D ≠ 0) (hD1 : W.valuation E D < 1) {x : E} (hx : Cong1 W D x) :
    ¬ W.valuation E x < 1 := fun h => by
  have h1 : W.valuation E (x - 1) < 1 := by
    rw [show x - 1 = (x - 1) / D * D by field_simp, map_mul]
    exact (mul_le_of_le_one_left' hx).trans_lt hD1
  have : W.valuation E (x - (x - 1)) < 1 := (Valuation.map_sub _ _ _).trans_lt (max_lt h h1)
  simp at this

theorem Cong1.div (hD : D ≠ 0) (hD1 : W.valuation E D < 1) {x y : E} (hx : Cong1 W D x)
    (hy : Cong1 W D y) : Cong1 W D (x / y) := by
  have hy1 := hy.not_lt hD hD1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  have : (x / y - 1) / D = ((x - 1) / D - (y - 1) / D) * y⁻¹ := by field_simp; ring
  rw [Cong1, this]
  exact (IntAt.sub W hx hy).mul W (intAt_inv W hy1)

theorem cong1_of_ordGe (hD : D ≠ 0) {m : ℕ} (hm : ordv W D ≤ m) {x : E}
    (h : OrdGe W m (x - 1)) : Cong1 W D x := by
  rw [Cong1, IntAt, map_div₀, div_le_one₀ (zero_lt_iff.2 (QuaternionKernel.Squares.val_ne_zero W hD))]
  refine h.trans ?_
  rw [QuaternionKernel.Squares.val_eq_exp W hD, WithZero.exp_le_exp, neg_le_neg_iff]
  exact hm

end Cong

/-! ### Places induced by embeddings into `k_v` -/

section Ind

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] {v : Place k}

theorem emb_eq (v : Place k) (x : k) : emb v x = algebraMap k (Kv v) x := rfl

theorem ord_emb (v : Place k) (x : k) : ord (emb v x) = ordv v x := by
  rw [ord, ordv, vl_adic, val_emb]

theorem vl_emb (v : Place k) (x : k) : vl (emb v x) = v.valuation k x := val_emb v x

/-- `W` is the place induced by `ι`. -/
def Ind (v : Place k) (ι : E →+* Kv v) (W : Place E) : Prop := ∀ x, W.valuation E x = vl (ι x)

theorem vl_int_le (ι : E →+* Kv v) (a : 𝓞 E) : vl (ι (up a)) ≤ 1 :=
  (Valuation.integer.integers ((vl (F := Kv v)).comap ι)).isIntegral_iff_v_le_one.1
    (IsIntegral.tower_top (R := ℤ) a.2)

/-- An embedding into `k_v` whose image meets every value induces a place. -/
theorem exists_ind (ι : E →+* Kv v) (h : ∀ γ, ∃ x, vl (ι x) = γ) : ∃ W, Ind v ι W := by
  obtain ⟨W, hW, -⟩ := Valuation.existsUnique_heightOneSpectrum_valuation_eq (𝓞 E)
    (w := (vl (F := Kv v)).comap ι) h (vl_int_le ι)
  exact ⟨W, fun x => by rw [hW]; rfl⟩

theorem exists_ind' {j : k →+* E} {ι : E →+* Kv v} (h : ∀ c, ι (j c) = emb v c) :
    ∃ W, Ind v ι W :=
  exists_ind ι fun γ => by
    obtain ⟨c, hc⟩ := v.valuation_surjective k γ
    exact ⟨j c, by rw [h, vl_emb, hc]⟩

variable {ι : E →+* Kv v} {W : Place E}

theorem Ind.ordv (h : Ind v ι W) (x : E) : ordv W x = ord (ι x) := by rw [QuaternionKernel.ordv, ord, h]

theorem Ind.unit (h : Ind v ι W) {x : E} : W.valuation E x = 1 ↔ vl (ι x) = 1 := by rw [h]

theorem Ind.und_eq [_root_.Algebra k E] (h : Ind v ι W)
    (hc : ∀ c, ι (algebraMap k E c) = emb v c) : und k W = v := by
  ext a
  rw [mem_und, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := E),
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := k), h]
  change vl (ι (algebraMap k E (a : k))) < 1 ↔ _
  rw [hc, vl_emb]

theorem Ind.notMem (h : Ind v ι W) {m : ℕ} (hm : vl (m : Kv v) = 1) : (m : 𝓞 E) ∉ W.asIdeal := by
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := E), h]
  simp [hm]

/-- Two embeddings over `k` inducing the same place agree on residues. -/
theorem sm_sub_of_ind {j : k →+* E} {ι' : E →+* Kv v} (h : Ind v ι W) (h' : Ind v ι' W)
    (hc : ∀ c, ι (j c) = emb v c) (hc' : ∀ c, ι' (j c) = emb v c) (x : E) :
    Sm 1 (ι' x - ι x) := by
  obtain ⟨c, hc1⟩ := exists_near v (ι x) 1
  have h1 : Sm 1 (ι (x - j c)) := by rw [map_sub, hc]; exact sm_symm hc1
  rw [sm_one_iff, ← h, h', ← sm_one_iff, map_sub, hc'] at h1
  exact sm_trans h1 hc1

/-- `x` is a `q`-th power modulo `W`. -/
def ResPow (q : ℕ) (W : Place E) (x : E) : Prop := ∃ z : E, W.valuation E (z ^ q - x) < 1

theorem resPow_iff_of_ind {q : ℕ} (hq : vl (q : Kv v) = 1) (h : Ind v ι W)
    (hd : ∀ w : Kv v, ∃ z, Sm 1 (ι z - w)) {x : E}
    (hx : W.valuation E x = 1) : ResPow q W x ↔ ∃ z : Kv v, z ^ q = ι x := by
  have hx' := h.unit.1 hx
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  constructor
  · rintro ⟨z, hz⟩
    rw [h, ← sm_one_iff, map_sub, map_pow] at hz
    obtain ⟨w, hw, -⟩ := exists_root_near hq (unit_of_pow hq0 (unit_of_sm_sub hx' hz)) hz
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    have hwu : vl w = 1 := unit_of_pow hq0 (hw ▸ hx')
    obtain ⟨z, hz⟩ := hd w
    refine ⟨z, ?_⟩
    rw [h, ← sm_one_iff, map_sub, map_pow, ← hw]
    exact sm_pow_sub_pow (sm_of_unit (unit_of_sm_sub hwu hz)) (sm_of_unit hwu) hz q

theorem ind_emb (W : Place E) : Ind W (emb W) W := fun x => (vl_emb W x).symm

theorem resPow_iff {q : ℕ} (hq : (q : 𝓞 E) ∉ W.asIdeal) {x : E} (hx : W.valuation E x = 1) :
    ResPow q W x ↔ LocPow q W x :=
  resPow_iff_of_ind (unit_natCast (mt (rc_dvd_iff W).1 hq)) (ind_emb W)
    (fun w => exists_near W w 1) hx

/-- Being a local `q`-th power transfers along an embedding over `k`. -/
theorem locPow_iff_of_ind {q : ℕ} (hq : vl (q : Kv v) = 1) {j : k →+* E} (h : Ind v ι W)
    (hc : ∀ c, ι (j c) = emb v c) {x : E} (hx : W.valuation E x = 1) :
    LocPow q W x ↔ ∃ z : Kv v, z ^ q = ι x := by
  rw [← resPow_iff (h.notMem hq) hx]
  exact resPow_iff_of_ind hq h (fun w => (exists_near v w 1).imp' j fun c h => by rwa [hc]) hx

end Ind

/-! ### The cyclotomic extension -/

section Cyc

variable (q : ℕ) [NeZero q] (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F]
  [_root_.Algebra L F] [IsCyclotomicExtension {q} L F]

theorem cyc_finrank_lt (hq : q.Prime) : Module.finrank L F < q := by
  have hζ := IsCyclotomicExtension.zeta_spec q L F
  have : NeZero (q : F) := ⟨by exact_mod_cast hq.ne_zero⟩
  rw [(hζ.powerBasis L).finrank, IsPrimitiveRoot.powerBasis_dim]
  have hd : minpoly L (IsCyclotomicExtension.zeta q L F) ∣ Polynomial.cyclotomic q L :=
    minpoly.dvd L _ (IsCyclotomicExtension.aeval_zeta q L F)
  refine (Polynomial.natDegree_le_of_dvd hd (Polynomial.cyclotomic_ne_zero q L)).trans_lt ?_
  rw [Polynomial.natDegree_cyclotomic]
  exact Nat.totient_lt q hq.one_lt

variable {q L F}

theorem cyc_nonempty_hom {M : Type} [Field M] [_root_.Algebra L M] {r : M}
    (hr : IsPrimitiveRoot r q) : Nonempty (F →ₐ[L] M) := by
  obtain ⟨e⟩ := IsCyclotomicExtension.nonempty_algEquiv_adjoin_of_exists_isPrimitiveRoot {q} L F M
    (by rintro n rfl -; exact ⟨r, hr⟩)
  exact ⟨(IntermediateField.val _).comp e.toAlgHom⟩

theorem cyc_aut_ext {g h : F ≃ₐ[L] F}
    (e : g (IsCyclotomicExtension.zeta q L F) = h (IsCyclotomicExtension.zeta q L F)) : g = h :=
  AlgEquiv.coe_toAlgHom_injective
    (((IsCyclotomicExtension.zeta_spec q L F).powerBasis L).algHom_ext e)

end Cyc

/-! ### Norms from a Galois extension -/

section Norm

variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [_root_.Algebra L F]
  [IsGalois L F]

omit [IsGalois L F] in
/-- The conjugate place. -/
theorem exists_conj (g : F ≃ₐ[L] F) (W : Place F) :
    ∃ W' : Place F, (∀ x, W'.valuation F x = W.valuation F (g x)) ∧ und L W' = und L W := by
  obtain ⟨W', hW', -⟩ := Valuation.existsUnique_heightOneSpectrum_valuation_eq (𝓞 F)
    (w := (W.valuation F).comap (g : F →+* F))
    ((W.valuation_surjective F).comp g.surjective)
    (fun a => W.valuation_le_one (RingOfIntegers.mapRingHom (g : F →+* F) a))
  have h : ∀ x, W'.valuation F x = W.valuation F (g x) := fun x => by rw [hW']; rfl
  refine ⟨W', h, ?_⟩
  ext a
  rw [mem_und, mem_und, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F),
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F), h]
  change W.valuation F (g (algebraMap L F (a : L))) < 1 ↔ _
  rw [g.commutes]; rfl

/-- The norm is `≡ 1 mod D` when `b` is at every place above. -/
theorem cong1_norm {w : Place L} {D : L} (hD : D ≠ 0) (hDi : IntAt w D) {b : F}
    (h : ∀ W : Place F, und L W = w → Cong1 W (algebraMap L F D) b) :
    Cong1 w D (_root_.Algebra.norm L b) := by
  obtain ⟨W, rfl⟩ := exists_und_eq F w
  have hD' : algebraMap L F D ≠ 0 := by simpa using hD
  have key : Cong1 W (algebraMap L F D) (algebraMap L F (_root_.Algebra.norm L b)) := by
    rw [_root_.Algebra.norm_eq_prod_automorphisms]
    refine cong1_prod hD' ((intAt_ext W D).2 hDi) _ _ fun g _ => ?_
    obtain ⟨W', h1, h2⟩ := exists_conj g W
    have := h W' h2
    rw [Cong1, IntAt, h1, map_div₀, map_sub, map_one, g.commutes] at this
    exact this
  rw [Cong1, ← map_one (algebraMap L F), ← map_sub, ← map_div₀, intAt_ext] at key
  exact key

end Norm

end TameCover

end
