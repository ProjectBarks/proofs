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

public import QuaternionKernel.Mass.Combine
public import QuaternionKernel.Iface.Count
public import QuaternionKernel.Iface.Local

/-!
# The shared interfaces in the form used by the assembly

`pls B Qv` are the places of `B` and `Qv`. Members of a family satisfy `Fixed.Shaped`,
`FamSplits` and `FamSigns`, and clean members are `Fixed.Member`s.
-/

@[expose] public section

namespace QuaternionKernel.Mass

set_option linter.unusedSectionVars false

open Real Filter NumberField Ideal IsDedekindDomain UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

/-! ### Boxes, ideals and local squares -/

/-- The same box as an object of `QuaternionKernel.Boxes`. -/
noncomputable def Box.toBoxes (B : Box K) : Boxes.Box K :=
  Boxes.Box.scaled B.ga B.ga_ne (fun w => ctOf (B.cfg w)) (fun w => rdOf (B.cfg w))
    fun _ => rdOf_pos _

theorem Box.mem_pts (B : Box K) {I : Ideal (𝓞 K)} {z₀ z : 𝓞 K} :
    z ∈ B.toBoxes.pts I z₀ ↔ z - z₀ ∈ I ∧ B.Mem z := by
  rw [Boxes.Box.mem_pts, Boxes.Box.mem_iff_coord]
  simp only [Box.toBoxes, Boxes.Box.scaled, Boxes.coord_mul, Boxes.coord_mixedEmbedding,
    Boxes.coord_mixedSpaceOfRealSpace]
  rfl

theorem Box.size_toBoxes (B : Box K) (I : Ideal (𝓞 K)) :
    B.toBoxes.size I = Boxes.sizeConst K / absNorm I * B.vol := by
  change Boxes.sizeConst K * B.vol / _ = _; ring

theorem span_ne_bot {x : 𝓞 K} (hx : x ≠ 0) : span {x} ≠ ⊥ := mt span_singleton_eq_bot.1 hx

open Classical in
/-- Computing `[x]` from a factorization. -/
theorem outIdl_eq {T : Finset (Pl K)} {x : 𝓞 K} (hx : x ≠ 0) {I J : Ideal (𝓞 K)}
    (h : span {x} = I * J) (hI : ∀ v : Pl K, I ≤ v.asIdeal → v ∈ T)
    (hJ : ∀ v ∈ T, ¬ J ≤ v.asIdeal) : outIdl T x = J := by
  have h0 : I * J ≠ 0 := h ▸ span_ne_bot hx
  have hI0 := left_ne_zero_of_mul h0
  have hJ0 := right_ne_zero_of_mul h0
  have e1 : (normalizedFactors I).filter (fun p => p ∉ T.image fun v => v.asIdeal) = 0 := by
    refine Multiset.filter_eq_nil.2 fun p hp hn => hn ?_
    have hpr := prime_of_normalized_factor p hp
    have hle := le_of_dvd (dvd_of_mem_normalizedFactors hp)
    exact Finset.mem_image.2 ⟨⟨p, isPrime_of_prime hpr, hpr.ne_zero⟩, hI _ hle, rfl⟩
  have e2 : (normalizedFactors J).filter (fun p => p ∉ T.image fun v => v.asIdeal) =
      normalizedFactors J := by
    refine Multiset.filter_eq_self.2 fun p hp hm => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hm
    exact hJ v hv (le_of_dvd (dvd_of_mem_normalizedFactors hp))
  unfold outIdl
  rw [h, normalizedFactors_mul hI0 hJ0, Multiset.filter_add, e1, e2, zero_add]
  exact associated_iff_eq.1 (prod_normalizedFactors hJ0)

theorem NearSq.locSq (hsq : SqCriteria K) {v : Pl K} {F : 𝓞 K} (h : NearSq v F) :
    QuaternionKernel.LocSq v F :=
  (hsq.hensel v F (coe_ne fun h0 => h.notMem (h0 ▸ zero_mem _))).2 h.val_lt

theorem NearSq.unitSq {v : Pl K} {F : 𝓞 K} (h : NearSq v F) : UnitSq v F :=
  ⟨F, 1, h.notMem, one_notMem v, by simp, by simpa [ResSq] using h.res⟩

theorem clsBound_of (h : ClassBound K) : ClsBound K 1 := by
  obtain ⟨c, Q₀, hc, h⟩ := h
  refine ⟨c, Q₀, hc, fun Q hQ => ?_⟩
  obtain ⟨e, he, h⟩ := h Q hQ
  exact ⟨e, he, fun L _ _ _ E hE hD => by
    rw [pow_one]; exact h L E.F E.rank E.nonsq ⟨E.α, E.α_sq⟩ hE hD⟩

theorem QuadExt.toIsQuad {L : Type} [Field L] [_root_.Algebra K L] (E : QuadExt K L) :
    IsQuad E.F L := ⟨E.rank, E.nonsq, E.α, E.α_sq⟩

/-! ### The fixed places -/

variable {Z : Setup}

/-- The places of `B` and the admissible set `Qv`. -/
def pls (B : Fixed Z) {m : ℕ} {Qv : Finset (Place Z.k)} (hQ : B.AdmSet m Qv) : Pls Z.k :=
  ⟨Z.S, B.T₀, B.q₀, Qv, B.S_sub, B.q₀_sub, fun v hv => (hQ.2.1 v hv).1⟩

theorem nonempty_of_reduced (h : Z.Reduced Z.S) : Z.S.Nonempty ∨ ∃ w, ¬ Z.Om w := by
  rcases Z.S.eq_empty_or_nonempty with h0 | h0
  · have : 0 < Fintype.card Z.Inf := by
      have := h.2
      rw [h0, Finset.card_empty] at this
      change 0 < Z.nInf
      omega
    obtain ⟨w⟩ := Fintype.card_pos_iff.1 this
    exact Or.inr ⟨w.1, w.2⟩
  · exact Or.inl h0

/-- `m₀ lev ∣ c`. -/
def FitsLev (B : Fixed Z) (l : Z.Lev) (c : 𝓞 Z.k) : Prop := c ∈ l.1 * span {B.δ.m₀}

theorem nonempty_levels' (B : Fixed Z) {m : ℕ} {Qv : Finset (Place Z.k)}
    (hQ : B.AdmSet m Qv) : Nonempty (Levels (pls B hQ) Z.Lev levSize (FitsLev B)) :=
  nonempty_levels (pls B hQ) (fun l : Z.Lev => l.1) (fun l => l.2) (span_ne_bot B.δ.supp.1)
    fun v hv hle => (B.δ.E_spec v (B.δ.supp.2 v (hle (mem_span_singleton_self _)))).1 hv

/-- The trace of an element of `Γ`. -/
noncomputable def trOf (g : Z.Gamma) : Z.k := (g : Z.G).tr

variable {B : Fixed Z} {m : ℕ} {Qv : Finset (Place Z.k)} {hQ : B.AdmSet m Qv}

theorem q0_eq : (pls B hQ).q0 = prodV B.q₀ := by simp [Pls.q0, ppow, prodV, pls]

theorem q0_supp : ∀ v : Place Z.k, prodV B.q₀ ≤ v.asIdeal → v ∈ B.T₀ := fun v hv => by
  rw [prodV, ← dvd_iff_le, v.prime.dvd_finsetProd_iff] at hv
  obtain ⟨w, hw, hd⟩ := hv
  obtain rfl : v = w := HeightOneSpectrum.ext
    (w.isMaximal.eq_of_le v.isPrime.ne_top (le_of_dvd hd)).symm
  exact (B.q₀_sub v hw).1

theorem goodModulus : B.GoodModulus Qv (pls B hQ).M := by
  refine ⟨(pls B hQ).M_ne_bot, fun v => (pls B hQ).M_le_iff.trans (pls B hQ).mem_all, ?_⟩
  rw [prodV, ← Finset.prod_pow]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun v _ => pow_dvd_pow _ (Nat.le_add_left 2 _)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ fun v hv =>
      (pls B hQ).mem_all.2 (Or.inl (B.q₀_sub v hv).1))

namespace Fam

variable (Φ : Fam (pls B hQ))

theorem params : FamParams Z Φ.A Φ.c := ⟨⟨Φ.pair.A_ne, Φ.pair.A_supp⟩, Φ.pair.c_ne, Φ.pair.c_out⟩

theorem splits {z : 𝓞 Z.k} (g : (pls B hQ).Good Φ.A Φ.c z) : FamSplits Qv Φ.A Φ.c z :=
  fun v hv => ⟨mem_of_mem_depth (Φ.pair.c_in v ((pls B hQ).mem_outer.2
    ⟨(pls B hQ).Qv_all hv, (pls B hQ).Qv_not_Sf hv⟩)), (g.near hv).unitSq⟩

/-- Cleanness of a member. -/
def CleanMem (z : 𝓞 Z.k) : Prop :=
  Squarefree (B.cls (radF Φ.A Φ.c z)) ∧ B.Clean Qv z (famH Φ.A Φ.c z)

variable {Φ} {z : 𝓞 Z.k}

theorem Mem.z_ne (hm : Φ.Mem z) : z ≠ 0 := left_ne_zero_of_mul hm.F_ne

theorem Mem.h_ne (hm : Φ.Mem z) : Φ.h z ≠ 0 := right_ne_zero_of_mul hm.F_ne

theorem Mem.cls_z (hm : Φ.Mem z) : span {z} = prodV B.q₀ * B.cls z ∧
    1 < absNm (B.cls z) ∧ absNm (B.cls z) ≤ nm (z : Z.k) := by
  obtain ⟨J, hJ, ho, h1, h2⟩ := hm.factor
  rw [q0_eq] at hJ
  rw [Fixed.cls, outIdl_eq hm.z_ne hJ q0_supp ho]
  exact ⟨hJ, by rw [absNm]; exact_mod_cast h1, h2⟩

theorem Mem.cls_h (hm : Φ.Mem z) : B.cls (famH Φ.A Φ.c z) = span {Φ.h z} :=
  outIdl_eq hm.h_ne (one_mul _).symm
    (fun v hv => (v.prime.not_dvd_one (dvd_iff_le.2 hv)).elim) hm.good.outside_h

theorem Mem.shaped (hm : Φ.Mem z) : B.Shaped Φ.A Φ.c z :=
  ⟨hm.z_ne, hm.cls_z.1, span_ne_bot hm.h_ne, hm.good.outside_h⟩

theorem Mem.cls_F (hm : Φ.Mem z) : B.cls (radF Φ.A Φ.c z) = B.cls z * span {Φ.h z} := by
  obtain ⟨J, hJ, ho⟩ := hm.good.factor_z
  rw [q0_eq] at hJ
  rw [Fixed.cls, Fixed.cls, outIdl_eq hm.z_ne hJ q0_supp ho]
  refine outIdl_eq hm.F_ne ?_ q0_supp (Pls.Outside.mul ho hm.good.outside_h)
  rw [← mul_assoc, ← hJ]; exact Pls.span_radicand _ _ _

theorem Mem.span_F (hm : Φ.Mem z) : span {Φ.F z} = (pls B hQ).q0 * B.cls (radF Φ.A Φ.c z) := by
  rw [hm.cls_F, q0_eq, ← mul_assoc, ← hm.cls_z.1]; exact Pls.span_radicand _ _ _

theorem Mem.cls_F_ne (hm : Φ.Mem z) : B.cls (radF Φ.A Φ.c z) ≠ 1 := by
  intro h
  have := hm.lt_h
  rw [hm.cls_F, mul_eq_one] at h
  rw [nm_coe, h.2, map_one] at this
  simp at this

theorem Mem.signs {R : InfinitePlace Z.k → ℝ} (hm : Φ.Mem z)
    (hc : Φ.B.cfg = cfgOf Z.Om R) : FamSigns Z (Φ.F z) := by
  intro w hw
  rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_re]
  exact ⟨fun ho => hm.F_neg (hc ▸ cfgOf_none ho), fun ho => hm.F_pos (hc ▸ cfgOf_some ho) hw⟩

theorem Mem.member {R : InfinitePlace Z.k → ℝ} (hsq : SqCriteria Z.k) (hm : Φ.Mem z)
    (hc : Φ.B.cfg = cfgOf Z.Om R) (hcl : Φ.CleanMem z) : B.Member Φ.A Φ.c z :=
  ⟨Φ.params, hm.shaped, hcl.1, hm.cls_F_ne,
    fun v hv => (hm.good.split v hv).locSq hsq, hm.signs hc⟩

/-- **Lemma 5** for a clean member. -/
theorem Mem.shallow {R : InfinitePlace Z.k → ℝ} (hsq : SqCriteria Z.k) (h5 : B.ShallowUnit)
    (hd : B.δ.Deepens) (hm : Φ.Mem z) (hc : Φ.B.cfg = cfgOf Z.Om R) (hcl : Φ.CleanMem z) :
    ∃ x y : Z.k, ∃ v ∈ Qv, B.δ.DeepUnit (Φ.F z) x y ∧ ShallowTr v (2 * x) :=
  h5 hd m Qv hQ Φ.A Φ.c z (hm.member hsq hc hcl) (Φ.splits hm.good) hcl.2

end Fam

/-- **Proposition 10** in the form used by the assembly. -/
theorem nonempty_cleanIn (h10 : B.CleanCount m) :
    Nonempty (CleanIn (pls B hQ) Fam.CleanMem) := by
  obtain ⟨c₉, η, e, hc₉, hη, h10⟩ := h10
  obtain ⟨X₀, hX⟩ := h10 Qv hQ _ goodModulus
  have hσ : 0 < Boxes.sizeConst Z.k / absNorm (pls B hQ).M :=
    div_pos (Boxes.sizeConst_pos Z.k) (one_pos.trans_le (one_le_absNorm (pls B hQ).M_ne_bot))
  refine ⟨⟨(pls B hQ).M, le_rfl, fun Bx => Bx.toBoxes.size (pls B hQ).M, _, _, c₉, η, X₀, e,
    hσ, hσ, hc₉, hη, fun Bx => (Bx.size_toBoxes _).ge, fun Bx => (Bx.size_toBoxes _).le,
    fun Φ z₀ h => ?_⟩⟩
  have hm : ∀ z ∈ Φ.B.toBoxes.pts (pls B hQ).M z₀, Φ.Mem z := fun z hz =>
    h.mem z (Φ.B.mem_pts.1 hz).1 (Φ.B.mem_pts.1 hz).2
  obtain ⟨U, hU, hcard, hcl⟩ := hX Φ.A Φ.c z₀ Φ.B.toBoxes h.large Φ.params fun z hz => by
    have mz := hm z hz
    obtain ⟨b1, b2⟩ := h.bound z (Φ.B.mem_pts.1 hz).1 (Φ.B.mem_pts.1 hz).2
    refine ⟨mz.shaped, Φ.splits mz.good, mz.cls_z.2.1, mz.cls_z.2.2.trans b1, ?_⟩
    rw [mz.cls_h, absNm, ← nm_coe]
    exact ⟨mz.lt_h, b2⟩
  refine ⟨U, hcard, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := Φ.B.mem_pts.1 (hU hz)
  have mz := hm z (hU hz)
  exact ⟨h1, h2, mz.good.sqFree_of_factor mz.span_F (hcl z hz).1, hcl z hz⟩

end QuaternionKernel.Mass
