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

public import QuaternionKernel.Lattice.SOrder
public import QuaternionKernel.Lattice.Dual
public import QuaternionKernel.Algebra.Global

/-!
# The trace pairing on `D` and lattices commensurable with the standard one
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace QuaternionKernel.Lattice

open NumberField Module QuaternionKernel.Algebra AddSubgroup

noncomputable section

variable {K : Type} [Field K] [NumberField K] {a b : K}

/-! ### Integrality -/

theorem integral_of_inR {c : K} (h : InR (𝓞 K) c) : IsIntegral ℤ c :=
  let ⟨r, hr⟩ := h; hr ▸ r.2

theorem inR_of_isIntegral {c : K} (h : IsIntegral ℤ c) : InR (𝓞 K) c := ⟨⟨c, h⟩, rfl⟩

theorem isZ_trace {c : K} (h : IsIntegral ℤ c) : IsZ (_root_.Algebra.trace ℚ K c) :=
  IsIntegrallyClosed.isIntegral_iff.1 (_root_.Algebra.isIntegral_trace (L := ℚ) h)

/-- The codifferent of `𝓞 K` has bounded denominator. -/
theorem exists_den_codiff : ∃ d : ℕ, d ≠ 0 ∧ ∀ z : K,
    (∀ t : 𝓞 K, IsZ (_root_.Algebra.trace ℚ K (z * t))) → IsIntegral ℤ ((d : K) * z) := by
  classical
  obtain ⟨d, hd, h⟩ := exists_common_den Finset.univ
    (fun j d => IsIntegral ℤ ((d : K) * (integralBasis K).traceDual j))
    (fun _ _ n h => nat_mul_integral h n) fun _ _ => exists_nat_integral _
  refine ⟨d, hd, fun z hz => ?_⟩
  rw [← (integralBasis K).traceDual.sum_repr z, Finset.mul_sum]
  refine IsIntegral.sum _ fun j _ => ?_
  obtain ⟨n, hn⟩ := hz (RingOfIntegers.basis K j)
  rw [Basis.traceDual_repr_apply, _root_.Algebra.traceForm_apply, integralBasis_apply, ← hn,
    Int.cast_smul_eq_zsmul, mul_smul_comm]
  exact (h j (Finset.mem_univ _)).smul n

/-! ### The pairing -/

variable (a b) in
/-- The pairing `Tr (trd (star x * y))`. -/
def ψ : Q K a b →+ Q K a b →+ ℚ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => _root_.Algebra.trace ℚ K (trd (star x * y))) fun y z => by simp [mul_add])
    fun x y => by ext z; simp [add_mul]

theorem ψ_apply (x y : Q K a b) : ψ a b x y = _root_.Algebra.trace ℚ K (trd (star x * y)) := rfl

theorem ψ_mul_left (e x y : Q K a b) : ψ a b (e * x) y = ψ a b x (star e * y) := by
  rw [ψ_apply, ψ_apply, star_mul, mul_assoc]

theorem ψ_mul_right (e x y : Q K a b) : ψ a b x (e * y) = ψ a b (star e * x) y := by
  rw [ψ_mul_left, star_star]

theorem ψ_smul_left (c : K) (x y : Q K a b) : ψ a b (c • x) y = ψ a b x (c • y) := by
  rw [ψ_apply, ψ_apply, star_smul', smul_mul_assoc, mul_smul_comm]

theorem trd_star_mul (x y : Q K a b) : trd (star x * y) = nrd (x + y) - nrd x - nrd y := by
  rw [nrd_add, ← trd_star (x * star y), star_mul, star_star, trd_mul_comm]; ring

/-- The dual of an order has bounded denominator. -/
theorem exists_dual_den (ha : a ≠ 0) (hb : b ≠ 0) {O : GMod a b} (hO : QuaternionKernel.IsOrder O) :
    ∃ κ : ℕ, κ ≠ 0 ∧ ∀ x : Q K a b, (∀ y ∈ O, IsZ (ψ a b x y)) → (κ : K) • x ∈ O := by
  obtain ⟨m, hm, h1, -⟩ := exists_nat_sandwich (isLat_of_isOrder hO)
  obtain ⟨d, hd, hcod⟩ := exists_den_codiff (K := K)
  obtain ⟨n, hn, hg⟩ := exists_common_den Finset.univ
    (fun i n => IsIntegral ℤ ((n : K) * (gram a b i)⁻¹)) (fun _ _ n h => nat_mul_integral h n)
    fun _ _ => exists_nat_integral _
  refine ⟨m * (n * d * m), by positivity, fun x hx => ?_⟩
  rw [Nat.cast_mul, mul_smul]
  refine h1 _ fun i => inR_of_isIntegral ?_
  have hc : IsIntegral ℤ ((d : K) * ((m : K) * (gram a b i * coord (star x) i))) := by
    refine hcod _ fun t => ?_
    have := hx _ (O.smul_mem t (h1 _ (bas_mem_std (R := 𝓞 K) i)))
    rw [ψ_apply, gsmul, smul_smul, mul_smul_comm, trd_smul, trd_mul_bas] at this
    convert this using 2; ring
  have key : IsIntegral ℤ (((n * d * m : ℕ) : K) * coord (star x) i) := by
    convert (hg i (Finset.mem_univ _)).mul hc using 1
    have := gram_ne_zero ha hb i
    push_cast; field_simp
  rw [coord_smul]
  have hs : coord (star x) i = coord x i ∨ coord (star x) i = -coord x i := by
    fin_cases i <;> simp [coord]
  rcases hs with e | e
  · rwa [e] at key
  · rw [e, mul_neg] at key; simpa using key.neg

/-! ### Lattices as additive subgroups -/

/-- `{x | e * x ∈ X}`. -/
def pre (e : Q K a b) (X : AddSubgroup (Q K a b)) : AddSubgroup (Q K a b) :=
  X.comap (AddMonoidHom.mulLeft e)

theorem mem_pre {e x : Q K a b} {X : AddSubgroup (Q K a b)} : x ∈ pre e X ↔ e * x ∈ X := Iff.rfl

theorem mem_pre_sc {c : K} {x : Q K a b} {X : AddSubgroup (Q K a b)} :
    x ∈ pre (sc c) X ↔ c • x ∈ X := by rw [mem_pre, sc_mul]

/-- `M` carries `X` into `Y`. -/
def Carries (M : ℕ) (X Y : AddSubgroup (Q K a b)) : Prop := ∀ x ∈ X, (M : K) • x ∈ Y

theorem nat_smul_mem' {X : AddSubgroup (Q K a b)} {x : Q K a b} (hx : x ∈ X) (n : ℕ) :
    (n : K) • x ∈ X := by
  rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx n

theorem Carries.trans {M N : ℕ} {X Y Z : AddSubgroup (Q K a b)} (h : Carries M X Y)
    (h' : Carries N Y Z) : Carries (N * M) X Z := fun x hx => by
  rw [Nat.cast_mul, mul_smul]; exact h' _ (h x hx)

theorem Carries.mul_left {M : ℕ} {X Y : AddSubgroup (Q K a b)} (h : Carries M X Y) (N : ℕ) :
    Carries (N * M) X Y := fun x hx => by
  rw [Nat.cast_mul, mul_smul]; exact nat_smul_mem' (h x hx) N

theorem Carries.mono {M : ℕ} {X Y X' Y' : AddSubgroup (Q K a b)} (h : Carries M X Y)
    (hX : X' ≤ X) (hY : Y ≤ Y') : Carries M X' Y' := fun x hx => hY (h x (hX hx))

theorem carries_one {X Y : AddSubgroup (Q K a b)} (h : X ≤ Y) : Carries 1 X Y := fun x hx => by
  rw [Nat.cast_one, one_smul]; exact h hx

/-- The standard lattice, scaled by `M⁻¹`. -/
def βs (M : ℕ) : (Idx K → ℤ) →+ Q K a b :=
  (AddMonoidHom.mulLeft (sc (M : K)⁻¹)).comp (β a b)

theorem βs_apply (M : ℕ) (z : Idx K → ℤ) : βs (a := a) (b := b) M z = (M : K)⁻¹ • β a b z :=
  sc_mul _ _

theorem mem_range_βs {M : ℕ} (hM : M ≠ 0) {x : Q K a b} :
    x ∈ (βs (a := a) (b := b) M).range ↔ (M : K) • x ∈ (β a b).range := by
  have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM
  constructor
  · rintro ⟨z, rfl⟩; rw [βs_apply, smul_inv_smul₀ hMK]; exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩; exact ⟨z, by rw [βs_apply, hz, inv_smul_smul₀ hMK]⟩

theorem index_comap_βs (X : AddSubgroup (Q K a b)) (M : ℕ) :
    (X.comap (βs M)).index = X.relIndex (βs M).range := by
  rw [← relIndex_top_right, relIndex_comap, ← AddMonoidHom.range_eq_map]

theorem index_nsmul_Idx (N : ℕ) :
    (nsmulAddMonoidHom (α := Idx K → ℤ) N).range.index = N ^ Fintype.card (Idx K) := by
  rw [index_range_nsmul, Module.finrank_fintype_fun_eq_card]

/-- If `N` carries `M⁻¹ β` into `X`, then `X` has finite index there. -/
theorem relIndex_βs_ne_zero {M N : ℕ} (hN : N ≠ 0) {X : AddSubgroup (Q K a b)}
    (h : Carries N (βs M).range X) : X.relIndex (βs M).range ≠ 0 := by
  rw [← index_comap_βs]
  refine fun h0 => pow_ne_zero _ hN ((index_nsmul_Idx (K := K) N).symm.trans
    (Nat.eq_zero_of_zero_dvd (h0 ▸ index_dvd_of_le ?_)))
  rintro _ ⟨z, rfl⟩
  change βs M (N • z) ∈ X
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K]; exact h _ ⟨z, rfl⟩

/-- `[M⁻¹ β : β] = M ^ n`. -/
theorem relIndex_β_βs {M : ℕ} (hM : M ≠ 0) :
    (β a b).range.relIndex (βs M).range = M ^ Fintype.card (Idx K) := by
  have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [← index_comap_βs, ← index_nsmul_Idx]
  congr 1; ext z
  change βs M z ∈ (β a b).range ↔ _
  rw [βs_apply]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, β_injective (a := a) (b := b) ?_⟩
    change β a b (M • w) = _
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K, hw, smul_inv_smul₀ hMK]
  · rintro ⟨w, rfl⟩
    refine ⟨w, ?_⟩
    change _ = (M : K)⁻¹ • β a b (M • w)
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hMK]

theorem range_β_le_βs {M : ℕ} (hM : M ≠ 0) : (β a b).range ≤ (βs M).range := fun _ hx =>
  (mem_range_βs hM).2 (nat_smul_mem' hx M)

theorem vol_βs {M : ℕ} (hM : M ≠ 0) :
    ((M ^ Fintype.card (Idx K) : ℕ) : ℝ) *
      vol (mixedEmbedding K (nrd (sc (M : K)⁻¹ : Q K a b))) = 1 := by
  have hMK : (M : K) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : mixedEmbedding K ((M : K) ^ 2) * mixedEmbedding K (nrd (sc (M : K)⁻¹ : Q K a b))
      = 1 := by
    rw [← map_mul, nrd_sc, ← mul_pow, mul_inv_cancel₀ hMK, one_pow, map_one]
  have e2 : mixedEmbedding K ((M : K) ^ 2) = algebraMap ℝ _ ((M : ℝ) ^ 2) := by
    simp only [map_pow, map_natCast]
  have h := congrArg (fun t => _root_.Algebra.norm ℝ t ^ 2) e
  simp only [map_mul, map_one, one_pow, mul_pow] at h
  rw [e2, _root_.Algebra.norm_algebraMap, mixedEmbedding.finrank, ← pow_mul, ← pow_mul] at h
  rw [Fintype.card_prod, Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex,
    RingOfIntegers.rank, show 4 * finrank ℚ K = 2 * (finrank ℚ K * 2) by ring]
  push_cast
  exact h

/-- `X` is commensurable with the standard lattice. -/
def Comm (X : AddSubgroup (Q K a b)) : Prop :=
  ∃ M : ℕ, M ≠ 0 ∧ Carries M X (β a b).range ∧ Carries M (β a b).range X

theorem Comm.relIndex_ne_zero {X Y : AddSubgroup (Q K a b)} (hX : Comm X) (hY : Comm Y) :
    X.relIndex Y ≠ 0 := by
  obtain ⟨M, hM, hY1, -⟩ := hY
  obtain ⟨N, hN, -, hX2⟩ := hX
  have hle : Y ≤ (βs M).range := fun x hx => (mem_range_βs hM).2 (hY1 x hx)
  have : Carries (N * M) (βs M).range X :=
    Carries.trans (fun x hx => (mem_range_βs hM).1 hx) hX2
  exact fun h0 => relIndex_βs_ne_zero (mul_ne_zero hN hM) this
    (relIndex_eq_zero_of_le_right hle h0)

theorem Comm.of_carries {X Y : AddSubgroup (Q K a b)} (hX : Comm X) {N : ℕ} (hN : N ≠ 0)
    (h1 : Carries N Y X) (h2 : Carries N X Y) : Comm Y :=
  let ⟨M, hM, h3, h4⟩ := hX
  ⟨M * N, mul_ne_zero hM hN, h1.trans h3, mul_comm N M ▸ h4.trans h2⟩

theorem Comm.between {X Y Z : AddSubgroup (Q K a b)} (hX : Comm X) (hZ : Comm Z)
    (h1 : X ≤ Y) (h2 : Y ≤ Z) : Comm Y :=
  let ⟨M, hM, _, h3⟩ := hX; let ⟨N, hN, h4, _⟩ := hZ
  ⟨M * N, mul_ne_zero hM hN, (h4.mono h2 le_rfl).mul_left M,
    mul_comm N M ▸ (h3.mono le_rfl h1).mul_left N⟩

theorem comm_of_isLat {L : GMod a b} (hL : IsLat L) : Comm L.toAddSubgroup :=
  let ⟨M, hM, h1, h2⟩ := exists_nat_sandwich hL
  ⟨M, hM, fun x hx => mem_range_β.2 (h2 x hx), fun x hx => h1 x (mem_range_β.1 hx)⟩

/-- A nonzero algebraic integer carries `X` into `Y` only if some natural number does,
provided `Y` is stable under `𝓞 K`. -/
theorem exists_carries_of_int {s : 𝓞 K} (hs : s ≠ 0) {X Y : AddSubgroup (Q K a b)}
    (hY : ∀ t : 𝓞 K, ∀ y ∈ Y, (t : K) • y ∈ Y) (h : ∀ x ∈ X, (s : K) • x ∈ Y) :
    ∃ m : ℕ, m ≠ 0 ∧ Carries m X Y := by
  obtain ⟨m, hm, t, ht⟩ := exists_nat_multiple hs
  refine ⟨m, hm, fun x hx => ?_⟩
  have := hY t _ (h x hx)
  rwa [smul_smul, ← map_mul, ← ht, map_natCast] at this

/-- **Short vectors in lattices of bounded covolume.** -/
theorem exists_short_of_relIndex (O : Ord a b) {A : AddSubgroup (Q K a b)} (hA : Comm A)
    (C : ℕ) : ∃ R : ℝ, ∀ (g : Ginf a b) (X : AddSubgroup (Q K a b)), Comm X →
      X.relIndex A ≤ C * A.relIndex X →
      ∃ y ∈ X, y ≠ 0 ∧ sz (star g.val * ι a b y) ≤ R := by
  obtain ⟨M₀, hM₀, hA1, hA2⟩ := hA
  obtain ⟨R, hR⟩ := O.exists_short ((C * A.relIndex (β a b).range : ℕ) : ℝ)
  refine ⟨R, fun g X ⟨M, hM, hX1, hX2⟩ hle => ?_⟩
  set N := M * M₀
  have hN : N ≠ 0 := mul_ne_zero hM hM₀
  have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hAT : A ≤ (βs N).range := fun x hx => (mem_range_βs hN).2 (hA1.mul_left M x hx)
  have hX1' : Carries N X (β a b).range := by rw [show N = M₀ * M from mul_comm _ _]; exact hX1.mul_left M₀
  have hXT : X ≤ (βs N).range := fun x hx => (mem_range_βs hN).2 (hX1' x hx)
  have hidx : (X.comap (βs N)).index ≠ 0 := by
    rw [index_comap_βs]
    exact relIndex_βs_ne_zero (mul_ne_zero hM hN)
      (Carries.trans (fun x hx => (mem_range_βs hN).1 hx) hX2)
  have hpos : 0 < A.relIndex X := Nat.pos_of_ne_zero
    (Comm.relIndex_ne_zero ⟨M₀, hM₀, hA1, hA2⟩ ⟨M, hM, hX1, hX2⟩)
  have hbound : (X.comap (βs N)).index ≤
      C * A.relIndex (β a b).range * N ^ Fintype.card (Idx K) := by
    rw [index_comap_βs]
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc A.relIndex X * X.relIndex (βs N).range = X.relIndex A * A.relIndex (βs N).range :=
          relIndex_cross hAT hXT
      _ ≤ C * A.relIndex X * (A.relIndex (β a b).range * N ^ Fintype.card (Idx K)) := by
          refine Nat.mul_le_mul hle ?_
          rw [← relIndex_β_βs (a := a) (b := b) hN]
          exact (relIndex_le_mul (by rw [relIndex_β_βs hN]; positivity)
            (Comm.relIndex_ne_zero (Y := (β a b).range) ⟨M₀, hM₀, hA1, hA2⟩
              ⟨1, one_ne_zero, carries_one le_rfl, carries_one le_rfl⟩)).2.trans_eq
            (mul_comm _ _)
      _ = _ := by ring
  obtain ⟨z, hz, hz0, hsz⟩ := hR g (sc (N : K)⁻¹) (X.comap (βs N))
    (by rw [nrd_sc]; exact pow_ne_zero _ (inv_ne_zero hNK)) hidx (by
      have h0 : 0 ≤ vol (mixedEmbedding K (nrd (sc (N : K)⁻¹ : Q K a b))) := sq_nonneg _
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) h0).trans_eq ?_
      rw [Nat.cast_mul, mul_assoc, vol_βs (a := a) (b := b) hN, mul_one])
  refine ⟨_, hz, fun h0 => hz0 (β_injective (a := a) (b := b) ?_), hsz⟩
  change sc (N : K)⁻¹ * β a b z = 0 at h0
  rw [sc_mul, smul_eq_zero] at h0
  rw [map_zero]; exact h0.resolve_left (inv_ne_zero hNK)

end

end QuaternionKernel.Lattice
