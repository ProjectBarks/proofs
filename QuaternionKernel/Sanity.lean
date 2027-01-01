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

public import QuaternionKernel.Algebra.Api
public import QuaternionKernel.Group.Setup

/-!
# Sanity checks

Checks that the definitions of `Challenge.lean` mean what is intended. Nothing in the proof
depends on this module.
-/

@[expose] public section

set_option linter.all false

open NumberField IsDedekindDomain
open scoped Topology

namespace QuaternionKernel.Sanity

noncomputable section

/-! ## 1. The norm, the trace and anisotropy -/

section Alg
variable {F : Type} [Field F] {a b : F}

theorem ne_zero_of_aniso (h : Aniso a b) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · rintro rfl
    exact one_ne_zero (congrArg QuaternionAlgebra.imI (h ⟨0, 1, 0, 0⟩ (by simp [nrd])))
  · rintro rfl
    exact one_ne_zero (congrArg QuaternionAlgebra.imJ (h ⟨0, 0, 1, 0⟩ (by simp [nrd])))

/-- `nrd` and `trd` are the coefficients of the reduced characteristic polynomial. -/
theorem cayley_hamilton (x : Quat a b) :
    x * x - trd x • x + algebraMap F (Quat a b) (nrd x) = 0 := by
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [nrd, trd] <;> ring

theorem add_star (x : Quat a b) : x + star x = algebraMap F (Quat a b) (trd x) := by
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [trd] <;> ring

/-- Anisotropy means that every nonzero element is invertible. -/
theorem aniso_iff_isUnit : Aniso a b ↔ ∀ x : Quat a b, x ≠ 0 → IsUnit x := by
  constructor
  · intro h x hx
    have hn : nrd x ≠ 0 := fun e => hx (h x e)
    have h1 : star x * x = nrd x • (1 : Quat a b) := by
      rw [star_mul_self, Algebra.algebraMap_eq_smul_one]
    have h2 : x * star x = nrd x • (1 : Quat a b) := by
      rw [Algebra.smul_def, mul_one, QuaternionAlgebra.algebraMap_eq]
      ext <;> simp [nrd] <;> ring
    refine ⟨⟨x, (nrd x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, h2, smul_smul, inv_mul_cancel₀ hn, one_smul]
    · rw [smul_mul_assoc, h1, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro h x hx
    by_contra hne
    obtain ⟨u, rfl⟩ := h x hne
    have := nrd_mul (u : Quat a b) ↑u⁻¹
    rw [Units.mul_inv, nrd_one, hx, zero_mul] at this
    exact one_ne_zero this

/-- A standard splitting of `(a, b)` with `b = s²`. -/
def toMat (s : F) (x : Quat a (s ^ 2)) : Matrix (Fin 2) (Fin 2) F :=
  !![x.re + s * x.imJ, a * (x.imI - s * x.imK); x.imI + s * x.imK, x.re - s * x.imJ]

/-- Under this splitting `nrd` is the determinant. -/
theorem det_toMat (s : F) (x : Quat a (s ^ 2)) : (toMat s x).det = nrd x := by
  simp [toMat, nrd, Matrix.det_fin_two]; ring

theorem trace_toMat (s : F) (x : Quat a (s ^ 2)) : (toMat s x).trace = trd x := by
  simp [toMat, trd, Matrix.trace_fin_two]; ring

theorem toMat_mul (s : F) (x y : Quat a (s ^ 2)) : toMat s (x * y) = toMat s x * toMat s y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Alg

/-! ## 2. Ramification at archimedean places -/

theorem aniso_real {a b : ℝ} : Aniso a b ↔ a < 0 ∧ b < 0 := by
  constructor
  · intro h
    constructor
    · by_contra hc
      have hp : 0 ≤ a := not_lt.1 hc
      exact one_ne_zero (congrArg QuaternionAlgebra.imI
        (h ⟨Real.sqrt a, 1, 0, 0⟩ (by simp [nrd, Real.sq_sqrt hp])))
    · by_contra hc
      have hp : 0 ≤ b := not_lt.1 hc
      exact one_ne_zero (congrArg QuaternionAlgebra.imJ
        (h ⟨Real.sqrt b, 0, 1, 0⟩ (by simp [nrd, Real.sq_sqrt hp])))
  · rintro ⟨ha, hb⟩ ⟨x, y, z, w⟩ h
    simp only [nrd] at h
    have h1 : 0 ≤ -a * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ -b * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    have h3 : 0 ≤ a * b * w ^ 2 := mul_nonneg hab.le (sq_nonneg _)
    have h0 := sq_nonneg x
    have ex : x = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)
    have ey : y = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      ((mul_eq_zero.1 (show -a * y ^ 2 = 0 by linarith)).resolve_left (by linarith))
    have ez : z = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      ((mul_eq_zero.1 (show -b * z ^ 2 = 0 by linarith)).resolve_left (by linarith))
    have ew : w = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      ((mul_eq_zero.1 (show a * b * w ^ 2 = 0 by linarith)).resolve_left hab.ne')
    subst ex ey ez ew; rfl

/-- At a real place, `Om` says that the norm is anisotropic over `ℝ`. -/
theorem om_iff_real (Q : Alg) {w : InfinitePlace Q.k} (hw : w.IsReal) :
    Q.Om w ↔ Aniso (InfinitePlace.embedding_of_isReal hw Q.a)
      (InfinitePlace.embedding_of_isReal hw Q.b) := by
  rw [aniso_real, Alg.Om,
    ← InfinitePlace.embedding_of_isReal_apply hw, ← InfinitePlace.embedding_of_isReal_apply hw]
  simp only [hw, true_and, Complex.ofReal_re]

/-- Over `ℂ` the norm is never anisotropic. -/
theorem not_aniso_complex (a b : ℂ) : ¬ Aniso a b := fun h => by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) two_pos
  exact one_ne_zero (congrArg QuaternionAlgebra.imJ (h ⟨c, 0, 1, 0⟩ (by simp [nrd, hc])))

theorem complex_mem_inf (Q : Alg) {w : InfinitePlace Q.k} (hw : w.IsComplex) : ¬ Q.Om w :=
  fun h => (InfinitePlace.not_isReal_iff_isComplex.2 hw) h.1

/-! ## 3. The set of places, written out literally -/

/-- A place of `k`. -/
abbrev V (k : Type) [Field k] [NumberField k] := InfinitePlace k ⊕ Place k

/-- `D` splits at the place. -/
def SplitsAt (Q : Alg) : V Q.k → Prop
  | .inl w => ¬ Q.Om w
  | .inr v => ¬ Q.Ram v

def NonComplex : ∀ {k : Type} [Field k] [NumberField k], V k → Prop
  | _, _, _, .inl w => w.IsReal
  | _, _, _, .inr _ => True

/-- The hypotheses of the theorem on a finite set of places, archimedean ones included. -/
def Literal (Q : Alg) (T : Finset (V Q.k)) : Prop :=
  (∀ w, Sum.inl w ∈ T) ∧ (∀ v, Sum.inr v ∈ T → ¬ Q.Ram v) ∧
    2 ≤ {p ∈ (T : Set (V Q.k)) | SplitsAt Q p}.ncard ∧
    ∃ p ∈ T, SplitsAt Q p ∧ NonComplex p

open Classical in
/-- The full set of places attached to the finite part `S`. -/
def full (Q : Alg) (S : Finset (Place Q.k)) : Finset (V Q.k) :=
  (Finset.univ : Finset (InfinitePlace Q.k)).disjSum S

theorem mem_full_inl (Q : Alg) (S : Finset (Place Q.k)) (w : InfinitePlace Q.k) :
    Sum.inl w ∈ full Q S := by simp [full]

theorem mem_full_inr (Q : Alg) (S : Finset (Place Q.k)) (v : Place Q.k) :
    Sum.inr v ∈ full Q S ↔ v ∈ S := by simp [full]

/-- Every finite set containing all archimedean places is `full S`. -/
theorem exists_full (Q : Alg) (T : Finset (V Q.k)) (hT : ∀ w, Sum.inl w ∈ T) :
    ∃ S, T = full Q S := by
  refine ⟨T.toRight, ?_⟩
  ext (w | v)
  · simp [hT, mem_full_inl]
  · simp [mem_full_inr]

theorem card_split (Q : Alg) (S : Finset (Place Q.k)) (hS : ∀ v ∈ S, ¬ Q.Ram v) :
    {p ∈ (full Q S : Set (V Q.k)) | SplitsAt Q p}.ncard = Q.nInf + S.card := by
  have e : {p ∈ (full Q S : Set (V Q.k)) | SplitsAt Q p} =
      (Sum.inl '' {w | ¬ Q.Om w}) ∪ (Sum.inr '' (S : Set (Place Q.k))) := by
    ext (w | v)
    · simp [SplitsAt, mem_full_inl]
    · simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_full_inr, SplitsAt, Set.mem_union,
        Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · exact fun h => Or.inr ⟨v, h.1, rfl⟩
      · rintro (⟨_, _, h⟩ | ⟨v', hv, h⟩)
        · cases h
        · cases h; exact ⟨hv, hS _ hv⟩
  rw [e, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset, Alg.nInf,
    ← Nat.card_eq_fintype_card]
  · rfl
  · rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h

/-- `InScope S` is the literal hypothesis on the full set of places. -/
theorem inScope_iff (Q : Alg) (S : Finset (Place Q.k)) : Q.InScope S ↔ Literal Q (full Q S) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨mem_full_inl Q S, fun v hv => h1 v ((mem_full_inr Q S v).1 hv),
      by rwa [card_split Q S h1], ?_⟩
    rcases h3 with ⟨v, hv⟩ | ⟨w, hw⟩
    · exact ⟨.inr v, (mem_full_inr Q S v).2 hv, h1 v hv, trivial⟩
    · exact ⟨.inl w.1, mem_full_inl Q S _, w.2, hw⟩
  · rintro ⟨_, h1, h2, p, hp, hs, hc⟩
    have h1' : ∀ v ∈ S, ¬ Q.Ram v := fun v hv => h1 v ((mem_full_inr Q S v).2 hv)
    rw [card_split Q S h1'] at h2
    refine ⟨h1', h2, ?_⟩
    rcases p with w | v
    · exact Or.inr ⟨⟨w, hs⟩, hc⟩
    · exact Or.inl ⟨v, (mem_full_inr Q S v).1 hp⟩

/-- The conclusion for every literal set of places. -/
theorem literal_conclusion (h : Conclusion) (Z : Setup) (T : Finset (V Z.k))
    (hT : Literal Z.toAlg T) :
    ∃ S, T = full Z.toAlg S ∧ (∀ X : Completion (Z.withS S), X.C = ⊥) ∧ (Z.withS S).CSP := by
  obtain ⟨S, rfl⟩ := exists_full Z.toAlg T hT.1
  exact ⟨S, rfl, h (Z.withS S) ((inScope_iff Z.toAlg S).2 hT)⟩

/-- Enlarging `S` by split places keeps it in scope. -/
theorem inScope_mono (Q : Alg) {S S' : Finset (Place Q.k)} (h : Q.InScope S) (hsub : S ⊆ S')
    (h' : ∀ v ∈ S', ¬ Q.Ram v) : Q.InScope S' :=
  ⟨h', h.2.1.trans (Nat.add_le_add_left (Finset.card_le_card hsub) _),
    h.2.2.imp (fun ⟨v, hv⟩ => ⟨v, hsub hv⟩) id⟩

/-! ## 4. `O ⊗ O_{k,S}` and `lev O_S` -/

section Order
variable {k : Type} [Field k] [NumberField k] {a b : k} (W : Set (Place k))

theorem supp_iff (s : 𝓞 k) : Supp W s ↔ s ∈ Localization.submonoid W := by
  rw [Localization.mem_submonoid_iff, mem_nonZeroDivisors_iff_ne_zero, Supp]
  exact ⟨fun ⟨h0, h⟩ => ⟨fun v hv hm => hv (h v hm), h0⟩,
    fun ⟨h, h0⟩ => ⟨h0, fun v hm => by_contra fun hv => h v hv hm⟩⟩

theorem osm (s : 𝓞 k) (x : Quat a b) : s • x = algebraMap (𝓞 k) k s • x :=
  (algebraMap_smul k s x).symm

theorem coe_ne {s : 𝓞 k} (hs : s ≠ 0) : algebraMap (𝓞 k) k s ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)).2 hs

/-- Every `S`-integer has a denominator in `Supp W`. -/
theorem den (c : W.integer k) : ∃ (s r : 𝓞 k), Supp W s ∧
    algebraMap (𝓞 k) k s * c = algebraMap (𝓞 k) k r := by
  obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (Localization.submonoid W) c
  refine ⟨s, r, (supp_iff W s).2 s.2, ?_⟩
  rw [mul_comm]; exact congrArg Subtype.val h

theorem inv_mem {s : 𝓞 k} (hs : Supp W s) : (algebraMap (𝓞 k) k s)⁻¹ ∈ W.integer k := by
  intro v hv
  have : v.valuation k (algebraMap (𝓞 k) k s) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem v).2 fun h => hv (hs.2 v h)
  rw [map_inv₀, this, inv_one]

/-- The image of `M ⊗ O_{k,W}` in `D`: the `O_{k,W}`-span of `M`. -/
def ext (M : Submodule (𝓞 k) (Quat a b)) : Submodule (W.integer k) (Quat a b) :=
  Submodule.span (W.integer k) (M : Set (Quat a b))

/-- The encoding by principal denominators is exactly the `O_{k,W}`-span. -/
theorem mem_ext (M : Submodule (𝓞 k) (Quat a b)) (x : Quat a b) :
    x ∈ ext W M ↔ ∃ s : 𝓞 k, Supp W s ∧ s • x ∈ M := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, supp_one, by rwa [one_smul]⟩
    | zero => exact ⟨1, supp_one, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hx⟩ := hx
      obtain ⟨t, ht, hy⟩ := hy
      refine ⟨s * t, hs.mul ht, ?_⟩
      rw [smul_add]
      refine add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact M.smul_mem _ hx
      · rw [mul_smul]; exact M.smul_mem _ hy
    | smul c x _ hx =>
      obtain ⟨s, hs, hx⟩ := hx
      obtain ⟨t, r, ht, e⟩ := den W c
      refine ⟨t * s, ht.mul hs, ?_⟩
      have : (t * s) • (c • x) = r • s • x := by
        rw [Subalgebra.smul_def, osm, osm, osm, smul_smul, smul_smul, map_mul, ← e]
        congr 1; ring
      rw [this]; exact M.smul_mem _ hx
  · rintro ⟨s, hs, hx⟩
    have := (ext W M).smul_mem ⟨_, inv_mem W hs⟩ (Submodule.subset_span hx)
    rwa [Subalgebra.smul_def, osm, inv_smul_smul₀ (coe_ne hs.1)] at this

theorem inOS_iff (O : Submodule (𝓞 k) (Quat a b)) (x : Quat a b) :
    InOS O W x ↔ x ∈ ext W O := (mem_ext W O x).symm

/-- `lev O_S`, the extension of `lev` to `O_{k,W}` times `O_S`. -/
theorem inIOS_iff (O : Submodule (𝓞 k) (Quat a b)) (I : Ideal (𝓞 k)) (x : Quat a b) :
    InIOS O W I x ↔ x ∈ I.map (algebraMap (𝓞 k) (W.integer k)) • ext W O := by
  have e : I.map (algebraMap (𝓞 k) (W.integer k)) • ext W O = ext W (I • O) := by
    apply le_antisymm
    · refine Submodule.smul_le.2 fun r hr y hy => ?_
      rw [Ideal.map, Ideal.span] at hr
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨r, hr, rfl⟩ := hr
        obtain ⟨s, hs, hy⟩ := (mem_ext W O y).1 hy
        refine (mem_ext W _ _).2 ⟨s, hs, ?_⟩
        rw [algebraMap_smul, smul_comm]; exact Submodule.smul_mem_smul hr hy
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_smul]; exact add_mem h1 h2
      | smul c r _ h => rw [smul_assoc]; exact Submodule.smul_mem _ c h
    · refine Submodule.span_le.2 fun y hy => ?_
      refine Submodule.smul_induction_on hy (fun r hr z hz => ?_) (fun _ _ h1 h2 => add_mem h1 h2)
      rw [SetLike.mem_coe, ← algebraMap_smul (W.integer k) r z]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) (Submodule.subset_span hz)
  rw [e, mem_ext]; rfl

/-- Every prime `v ∈ W` contains an element supported on `W`. -/
theorem exists_supp_mem {v : Place k} (hv : v ∈ W) : ∃ s ∈ v.asIdeal, Supp W s := by
  have hmem : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 k)) :=
    mem_nonZeroDivisors_of_ne_zero v.ne_bot
  set n := Fintype.card (ClassGroup (𝓞 k))
  have hn : n ≠ 0 := Fintype.card_ne_zero
  obtain ⟨s, hs⟩ : (v.asIdeal ^ n).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hmem n),
      ← pow_card_eq_one (x := ClassGroup.mk0 ⟨v.asIdeal, hmem⟩), ← map_pow]; rfl
  have hs' : v.asIdeal ^ n = Ideal.span {s} := hs
  refine ⟨s, Ideal.pow_le_self hn (hs' ▸ Ideal.mem_span_singleton_self s), fun e => ?_,
    fun w hw => ?_⟩
  · exact pow_ne_zero n v.ne_bot (by rw [hs', e]; simp)
  · have hle : v.asIdeal ≤ w.asIdeal :=
      w.isPrime.le_of_pow_le (hs'.trans_le ((Ideal.span_singleton_le_iff_mem _).2 hw))
    rwa [← HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)]

/-- Every nonzero ideal of `O_{k,W}` is generated by a level. -/
theorem exists_level (J : Ideal (W.integer k)) (hJ : J ≠ ⊥) :
    ∃ l : Level W, l.1.map (algebraMap (𝓞 k) (W.integer k)) = J := by
  have hm := IsLocalization.map_under (Localization.submonoid W) (W.integer k) J
  have hI : J.under (𝓞 k) ≠ ⊥ := fun h => hJ (by rw [← hm, h, Ideal.map_bot])
  refine ⟨⟨J.under (𝓞 k), hI, fun v hv hle => ?_⟩, hm⟩
  obtain ⟨I', hI'⟩ := Ideal.dvd_iff_le.2 hle
  obtain ⟨s, hs, hss⟩ := exists_supp_mem W hv
  have htop : v.asIdeal.map (algebraMap (𝓞 k) (W.integer k)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs)
      (IsLocalization.map_units (M := Localization.submonoid W) _ ⟨s, (supp_iff W s).1 hss⟩)
  have h2 : I'.map (algebraMap (𝓞 k) (W.integer k)) = J := by
    rw [← hm, hI', Ideal.map_mul, htop, Ideal.top_mul]
  have h3 : I' ≤ J.under (𝓞 k) := h2 ▸ Ideal.le_comap_map
  have hI'0 : I' ≠ ⊥ := fun h => hI (by rw [hI', h, Ideal.mul_bot])
  have h4 : v.asIdeal * I' = ⊤ * I' := by
    rw [Ideal.top_mul, ← hI']; exact le_antisymm (hI' ▸ Ideal.mul_le_right) h3
  exact v.isPrime.ne_top (mul_right_cancel₀ hI'0 h4)

/-- A level generates a nonzero ideal of `O_{k,W}`. -/
theorem level_map_ne_bot (l : Level W) : l.1.map (algebraMap (𝓞 k) (W.integer k)) ≠ ⊥ := by
  rw [Ne, Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective (W.integer k)
    (Localization.submonoid_le_nonZeroDivisors W))]
  exact l.2.1

end Order

/-! ## 5. The finite-index form and the completion -/

/-- `CSP` says that every finite-index subgroup of `Γ` contains all `g ≡ 1` modulo some
nonzero ideal of `O_{k,S}`. -/
theorem csp_iff_ideals (Z : Setup) : Z.CSP ↔ ∀ H : Subgroup Z.Gamma, H.FiniteIndex →
    ∃ J : Ideal ((Z.S : Set (Place Z.k)).integer Z.k), J ≠ ⊥ ∧
      ∀ g : Z.Gamma, (g : Z.G).val - 1 ∈ J • ext (Z.S : Set (Place Z.k)) Z.O → g ∈ H := by
  constructor
  · intro h H hH
    obtain ⟨l, hl⟩ := h H hH
    exact ⟨_, level_map_ne_bot _ l, fun g hg => hl ((inIOS_iff _ _ _ _).2 hg)⟩
  · intro h H hH
    obtain ⟨J, hJ, hJH⟩ := h H hH
    obtain ⟨l, rfl⟩ := exists_level _ J hJ
    exact ⟨l, fun g hg => hJH g ((inIOS_iff _ _ _ _).1 hg)⟩

/-! ## 6. Independence of the presentation -/

section Invariance
variable {F : Type} [Field F] {a b a' b' : F}

theorem ch {a b : F} (x : Quat a b) :
    x * x = trd x • x - nrd x • (1 : Quat a b) := by
  rw [Algebra.smul_def (nrd x), mul_one, QuaternionAlgebra.algebraMap_eq]
  ext <;> simp [nrd, trd] <;> ring

/-- Any isomorphism of presentations carries `nrd` to `nrd`. -/
theorem nrd_equiv (e : Quat a b ≃ₐ[F] Quat a' b') (x : Quat a b) : nrd (e x) = nrd x := by
  by_cases hx : x = algebraMap F (Quat a b) x.re
  · rw [hx, AlgEquiv.commutes]
    simp [nrd, QuaternionAlgebra.algebraMap_eq]
  · have h1 := congrArg e (ch x)
    rw [map_mul, map_sub, map_smul, map_smul, map_one, ch] at h1
    have h2 : (trd (e x) - trd x) • e x = (nrd (e x) - nrd x) • (1 : Quat a' b') := by
      rw [sub_smul, sub_smul, sub_eq_sub_iff_sub_eq_sub]; exact h1
    have h3 : trd (e x) - trd x = 0 := by
      by_contra hne
      apply hx
      have h4 : e x = e (algebraMap F _ ((trd (e x) - trd x)⁻¹ * (nrd (e x) - nrd x))) := by
        rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, mul_smul, ← h2,
          inv_smul_smul₀ hne]
      exact QuaternionAlgebra.eq_re_of_eq_coe (e.injective h4)
    rw [h3, zero_smul] at h2
    have h5 := congrArg QuaternionAlgebra.re h2
    simp at h5
    exact sub_eq_zero.1 h5.symm

/-- Isomorphic presentations have isomorphic norm-one groups. -/
def sl1Equiv (e : Quat a b ≃ₐ[F] Quat a' b') : SL1 a b ≃* SL1 a' b' where
  toFun g := ⟨e g.val, by rw [nrd_equiv, g.norm_eq]⟩
  invFun g := ⟨e.symm g.val, by rw [nrd_equiv, g.norm_eq]⟩
  left_inv g := SL1.ext (e.symm_apply_apply _)
  right_inv g := SL1.ext (e.apply_symm_apply _)
  map_mul' g h := SL1.ext (map_mul e _ _)

end Invariance

/-! ## 7. Splitting, the group `Γ`, topologies and levels -/

section Topo
open Group Filter Topology
variable {Z : Setup}

/-- `Γ` is exactly the set of norm-one elements of `O_S`. -/
theorem mem_gamma (g : Z.G) : g ∈ Z.Gamma ↔ Z.InS g.val :=
  QuaternionKernel.Algebra.mem_gammaW_iff Z.isOrder

/-- `D` splits at a finite place exactly when `D_v ≅ M₂(k_v)`. -/
theorem not_ram_iff (Q : Alg) (v : Place Q.k) :
    ¬ Q.Ram v ↔ Nonempty (Q.Dv v ≃ₐ[Kv v] Matrix (Fin 2) (Fin 2) (Kv v)) := by
  have : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap Q.k (Kv v)).injective
  obtain ⟨ha, hb⟩ := ne_zero_of_aniso Q.aniso
  have ha' := (map_ne_zero (algebraMap Q.k (Kv v))).2 ha
  have hb' := (map_ne_zero (algebraMap Q.k (Kv v))).2 hb
  rw [Alg.Ram, QuaternionKernel.Algebra.aniso_iff ha' hb', not_not, QuaternionKernel.Algebra.splits_iff_equiv ha' hb']

/-- At a real place, `D` splits exactly when the base change to `ℝ` is `M₂(ℝ)`. -/
theorem not_om_iff (Q : Alg) {w : InfinitePlace Q.k} (hw : w.IsReal) :
    ¬ Q.Om w ↔ Nonempty (Quat (InfinitePlace.embedding_of_isReal hw Q.a)
      (InfinitePlace.embedding_of_isReal hw Q.b) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨ha, hb⟩ := ne_zero_of_aniso Q.aniso
  have ha' := (map_ne_zero (InfinitePlace.embedding_of_isReal hw)).2 ha
  have hb' := (map_ne_zero (InfinitePlace.embedding_of_isReal hw)).2 hb
  rw [← QuaternionKernel.Algebra.splits_iff_equiv ha' hb', QuaternionKernel.Algebra.splits_real_iff ha' hb', Alg.Om,
    ← InfinitePlace.embedding_of_isReal_apply hw, ← InfinitePlace.embedding_of_isReal_apply hw]
  simp only [hw, true_and, Complex.ofReal_re, not_and_or, not_lt]
  exact or_congr ⟨fun h => lt_of_le_of_ne h ha'.symm, le_of_lt⟩
    ⟨fun h => lt_of_le_of_ne h hb'.symm, le_of_lt⟩

/-- At a complex place `D` always splits. -/
theorem complex_splits (Q : Alg) (w : InfinitePlace Q.k) :
    Nonempty (Quat (w.embedding Q.a) (w.embedding Q.b) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨ha, hb⟩ := ne_zero_of_aniso Q.aniso
  exact (QuaternionKernel.Algebra.splits_iff_equiv ((map_ne_zero _).2 ha) ((map_ne_zero _).2 hb)).1
    (QuaternionKernel.Algebra.splits_complex _ _)

/-- The topology that any `Completion` induces on `G(k)` is the S-arithmetic topology:
its neighbourhoods of `1` are the sets containing a finite-index subgroup of `Γ`. -/
theorem arithmetic_topology (X : Completion Z) (T : Set Z.G) :
    T ∈ comap X.ι (𝓝 (1 : X.E)) ↔
      ∃ H : Subgroup Z.Gamma, H.FiniteIndex ∧ ∀ g ∈ H, (g : Z.G) ∈ T := by
  constructor
  · rintro ⟨U, hU, hUT⟩
    obtain ⟨V, hV, hVU⟩ := X.basisE U hU
    exact ⟨_, finiteIndex_of_isOpen hV, fun g hg => hUT (hVU hg)⟩
  · rintro ⟨H, hH, hHT⟩
    obtain ⟨V, hV, hVH⟩ := X.universal H hH
    let W : Subgroup X.E := V ⊓ (K0 X).comap X.θ
    have hW : IsOpen (W : Set X.E) := hV.inter ((isOpen_K0 (X := X)).preimage X.continuous_θ)
    refine ⟨W, hW.mem_nhds W.one_mem, fun g hg => ?_⟩
    exact hHT ⟨g, θ_ι_mem_K0.1 hg.2⟩ ((hVH _).1 hg.1)

/-- The topology that `G(A_S)` induces on `G(k)` is the S-congruence topology. -/
theorem congruence_topology (X : Completion Z) (T : Set Z.G) :
    T ∈ comap (fun g => X.θ (X.ι g)) (𝓝 (1 : X.A)) ↔
      ∃ l : Z.Lev, ∀ g ∈ Z.cong l, ((g : Z.Gamma) : Z.G) ∈ T := by
  constructor
  · rintro ⟨U, hU, hUT⟩
    obtain ⟨l, hl⟩ := (X.basisA U).1 hU
    exact ⟨l, fun g hg => hUT (hl (mem_Kl.1 (θ_ι_mem_Kl.2 hg)))⟩
  · rintro ⟨l, hl⟩
    refine ⟨Kl X l, (isOpen_Kl l).mem_nhds (one_mem _), fun g hg => ?_⟩
    exact hl ⟨g, θ_ι_mem_K0.1 (Kl_le_K0 l hg)⟩ (θ_ι_mem_Kl.1 hg)

/-- `E` is locally compact. -/
theorem locally_compact (X : Completion Z) : LocallyCompactSpace X.E :=
  X.compact.locallyCompactSpace_of_mem_nhds_of_group (x := 1) (by
    have h := (isOpen_K0 (X := X)).preimage X.continuous_θ
    have e : {e : X.E | ∀ v : Z.Out, Z.InK v.1 0 (X.comp v (X.θ e))} =
        X.θ ⁻¹' (K0 X : Set X.A) := Set.ext fun _ => mem_K0.symm
    rw [e]; exact h.mem_nhds (show X.θ 1 ∈ K0 X by rw [map_one]; exact one_mem _))

/-- The local groups `K_v(n)` form a basis of neighbourhoods of `1` for the topology of
coordinates on `G_v`. -/
theorem local_topology (v : Place Z.k) (T : Set (Z.Gv v)) :
    T ∈ comap (fun g : Z.Gv v => co g.val) (𝓝 (co (1 : Z.Dv v))) ↔
      ∃ n : ℕ, ∀ g, Z.InK v n g → g ∈ T := by
  have hL := isLat_of_isOrder Z.isOrder
  obtain ⟨R, hR⟩ := hL.bdd v
  obtain ⟨r, hr, hr'⟩ := hL.nbhd v
  have hsub : ∀ g : Z.Gv v, co (g.val - 1) = co g.val - co (1 : Z.Dv v) := fun g =>
    map_sub _ _ _
  have hmem : ∀ n g, Z.InK v n g ↔ ∃ y ∈ cpl Z.O v, g.val - 1 = (uv v ^ n) • y := fun n g =>
    mem_pow_smul Z.isOrder n
  have hsm : ∀ (c : Kv v) (y : Z.Dv v), co (c • y) = c • co y := fun c y => map_smul _ _ _
  constructor
  · rintro ⟨U, hU, hUT⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < |R| + 1))
      (norm_unif_lt_one v)
    refine ⟨n, fun g hg => hUT (hεU ?_)⟩
    obtain ⟨y, hy, e⟩ := (hmem n g).1 hg
    rw [Metric.mem_ball, dist_eq_norm, ← hsub, e, hsm, norm_smul, norm_pow]
    rw [lt_div_iff₀ (by positivity)] at hn
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
    linarith [hR y hy, le_abs_self R]
  · rintro ⟨n, hn⟩
    have hp : 0 < ‖uv v ^ n‖ := norm_pos_iff.2 (uv_pow_ne v n)
    refine ⟨Metric.closedBall _ (‖uv v ^ n‖ * r), Metric.closedBall_mem_nhds _ (by positivity),
      fun g hg => hn g ((hmem n g).2 ⟨(uv v ^ n)⁻¹ • (g.val - 1), hr' _ ?_,
        (smul_inv_smul₀ (uv_pow_ne v n) _).symm⟩)⟩
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, ← hsub] at hg
    rw [hsm, norm_smul, norm_inv, inv_mul_le_iff₀ hp]
    exact hg

/-- Every level is determined by its exponents, and arbitrary exponents at finitely many
places outside `S` are realized. -/
theorem exists_level_ge (T : Finset Z.Out) (n : Z.Out → ℕ) :
    ∃ l : Z.Lev, ∀ v ∈ T, n v ≤ expo v.1 l.1 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨levOne _, by simp⟩
  | insert v T _ ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨levMul l (levPow v.2 (n v)), fun w hw => ?_⟩
    rw [← ordI_eq _ (levMul l (levPow v.2 (n v))).2.1]
    change _ ≤ ordI w.1 (l.1 * (levPow v.2 (n v)).1)
    rw [ordI_mul _ l.2.1 (levPow v.2 (n v)).2.1]
    rcases Finset.mem_insert.1 hw with rfl | hw
    · rw [ordI_levPow]; omega
    · have := hl w hw
      rw [← ordI_eq _ l.2.1] at this; omega

/-- A nonzero ideal of `O_k` that meets `S` gives the same congruence subgroup as its part
outside `S`. -/
theorem cong_levOut {I : Ideal (𝓞 Z.k)} (hI : I ≠ ⊥) :
    congW Z.isOrder (Z.S : Set (Place Z.k)) I = Z.cong (levOut _ hI) := by
  ext g
  change g ∈ congW _ _ I ↔ g ∈ congW _ _ _
  rw [mem_congW_iff hI, mem_congW_iff (levOut _ hI).2.1]
  refine forall₂_congr fun v hv => ?_
  rw [← ordI_eq v hI, ← ordI_eq v (levOut _ hI).2.1, ordI_levOut hI hv]

/-- For `S` empty, `O_S = O`. -/
theorem inS_empty (hS : Z.S = ∅) (x : Z.D) : Z.InS x ↔ x ∈ Z.O := by
  rw [QuaternionKernel.Algebra.mem_iff_comp (QuaternionKernel.Algebra.isOrder_setup Z).toIsLat]
  change InOS _ _ _ ↔ _
  rw [(QuaternionKernel.Algebra.orderApi Z).inOS_iff, hS]
  simp only [Finset.coe_empty, Set.mem_empty_iff_false, not_false_eq_true, true_implies]
  rfl

end Topo

/-! ## 8. The conclusion for one completion -/

section Kernel
variable {Z : Setup} (X : Completion Z)

/-- The conclusion for one completion: `θ` is an isomorphism of topological groups over the
diagonal embedding, its kernel is trivial, and `G(k)` is dense in `G(A_S)`. -/
def TrivialKernel : Prop :=
  (∃ e : X.E ≃ₜ* X.A, ∀ x, e x = X.θ x) ∧ Subsingleton X.θ.ker ∧
    (∀ g v, X.comp v (X.θ (X.ι g)) = Z.toLoc v.1 g) ∧ DenseRange (X.θ.comp X.ι)

theorem trivialKernel (h : X.C = ⊥) : TrivialKernel X := by
  have hb : Function.Bijective X.θ := ⟨(MonoidHom.ker_eq_bot_iff _).1 h, X.surjective_θ⟩
  let e := MulEquiv.ofBijective X.θ hb
  refine ⟨⟨{ e, e.toEquiv.toHomeomorphOfContinuousOpen X.continuous_θ X.isOpenMap_θ with },
    fun _ => rfl⟩, ?_, X.θ_ι, X.surjective_θ.denseRange.comp X.dense_ι X.continuous_θ⟩
  rw [show X.θ.ker = ⊥ from h]; infer_instance

end Kernel

/-! ## 9. The excluded case -/

/-- Sets with only complex split places are excluded. -/
theorem complex_only_excluded (Q : Alg) (h : ¬ Q.HasReal) : ¬ Q.InScope ∅ := fun h' => by
  rcases h'.2.2 with ⟨_, hv⟩ | hr
  · simp at hv
  · exact h hr

end

end QuaternionKernel.Sanity
