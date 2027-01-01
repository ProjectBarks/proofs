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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.KernelCore.MN.Base
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
# The binorm principle for a cyclic extension of prime degree and a Galois extension, with control above `m`.
-/

set_option autoImplicit false

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open TauCeti TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped TensorProduct AdicCompletionExtension

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.MN

noncomputable section
/-- Ideles. -/
abbrev Idl (K : Type) [Field K] [NumberField K] : Type := IdeleGroup (𝓞 K) K

/-- Idele classes. -/
abbrev Cls (K : Type) [Field K] [NumberField K] : Type := IdeleClassGroup (𝓞 K) K

section One

variable {K : Type} [Field K] [NumberField K]

/-- The principal idele. -/
abbrev pr : Kˣ →* Idl K := IdeleGroup.unitEmbedding (𝓞 K) K

/-- The local component of a global unit. -/
abbrev lc (v : Pl K) (x : Kˣ) : (v.adicCompletion K)ˣ :=
  Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x

theorem valued_alg (v : Pl K) (x : K) : Valued.v (algebraMap K (v.adicCompletion K) x) = vl v x :=
  valuedAdicCompletion_eq_valuation' v x

theorem coord_pr (v : Pl K) (x : Kˣ) : v.ideleFiniteCoord (pr x) = lc v x :=
  ideleFiniteCoord_unitEmbedding v x

theorem valued_lc (v : Pl K) (x : Kˣ) : Valued.v (lc v x : v.adicCompletion K) = vl v x :=
  valued_alg v x

theorem valued_lc_sub_one (v : Pl K) (x : Kˣ) :
    Valued.v ((lc v x : v.adicCompletion K) - 1) = vl v ((x : K) - 1) := by
  rw [← coord_pr]; exact valued_ideleFiniteCoord_unitEmbedding_sub_one v x

/-- Restriction of an idele to a finite set of finite places. -/
theorem exists_restrict (x : Idl K) (S : Finset (Pl K)) [DecidableEq (Pl K)] :
    ∃ y z : Idl K, z * y = x ∧
      (∀ v, v.ideleFiniteCoord y = if v ∈ S then v.ideleFiniteCoord x else 1) ∧
      (∀ v, v.ideleFiniteCoord z = if v ∈ S then 1 else v.ideleFiniteCoord x) ∧
      ∀ w : InfinitePlace K, w.ideleInfiniteCoord y = 1 := by
  classical
  obtain ⟨y, z, h, h1, h2, h3, -⟩ := NumberField.IdeleGroup.exists_mul_eq_coord_ite x S ∅
  exact ⟨y, z, h, h1, h2, fun w ↦ by simpa using h3 w⟩

/-- A modulus supported above `m` that is at least as deep as `m ^ k`. -/
theorem exists_modulus {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    ∃ 𝔪 : Modulus K, 𝔪.infinitePart = ∅ ∧ (∀ v : Pl K, v.asIdeal ∣ 𝔪.finitePart → Abv m v) ∧
      ∀ v : Pl K, Abv m v → v.asIdeal ∣ 𝔪.finitePart ∧
        exp (-(𝔪.exponent v : ℤ)) ≤ vl v (m : K) ^ k := by
  classical
  obtain ⟨j, hj⟩ := exists_bound (abvSet K m) (fun v j ↦ exp (-(j : ℤ)) ≤ vl v (m : K) ^ k)
    (fun v a b hab h ↦ le_trans (exp_le_exp.2 (by omega)) h)
    fun v _ ↦ exists_exp_neg_le (pow_ne_zero _ (vl_natCast_ne_zero v hm))
  let 𝔪 : Modulus K :=
    { finitePart := ∏ v ∈ abvSet K m, v.asIdeal ^ (j + 1)
      finitePart_ne_bot := by
        rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
        exact fun v _ ↦ pow_ne_zero _ (by simpa using v.ne_bot)
      infinitePart := ∅ }
  refine ⟨𝔪, rfl, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨w, hw, hvw⟩ := (Prime.dvd_finsetProd_iff v.prime _).1 hv
    have := v.prime.dvd_of_dvd_pow hvw
    have heq : v = w := HeightOneSpectrum.ext
      ((w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd this)).symm)
    exact heq ▸ (mem_abvSet hm).1 hw
  · have hv' := (mem_abvSet hm).2 hv
    have hd : v.asIdeal ^ (j + 1) ∣ 𝔪.finitePart := Finset.dvd_prod_of_mem _ hv'
    have he := (Modulus.pow_dvd_finitePart_iff_le_exponent 𝔪 v).1 hd
    exact ⟨(dvd_pow_self _ (Nat.succ_ne_zero j)).trans hd,
      le_trans (exp_le_exp.2 (by omega)) (hj v hv')⟩

/-- Sufficiently deep units are `n`-th powers above `m`. -/
theorem exists_pow_of_nr {m n : ℕ} (hm : m ≠ 0) (hn0 : n ≠ 0) :
    ∃ k : ℕ, ∀ c : Kˣ, Nr m k (c : K) → ∀ v : Pl K, Abv m v →
      lc v c ∈ (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range := by
  obtain ⟨k, hk⟩ := exists_bound (abvSet K m) (fun v k ↦ ∀ c : Kˣ, Nr m k (c : K) →
      lc v c ∈ (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range)
    (fun v a b hab h c hc ↦ h c (hc.mono hab)) fun v hv ↦ by
      have hv' := (mem_abvSet hm).1 hv
      let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      have hn : (n : v.adicCompletion K) ≠ 0 := Nat.cast_ne_zero.2 hn0
      set e := natCastValuation (v.adicCompletion K) n hn with he
      have hle := unitFiltration_le_range_powMonoidHom hn (i := e + 1) fun p hp hpK hpn ↦
        natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn (Nat.lt_succ_self _) hp hpK hpn
      obtain ⟨k, hk⟩ := exists_pow_le hv' (b := exp (-((e + 1 + e : ℕ) : ℤ))) exp_ne_zero
      refine ⟨k + 1, fun c hc ↦ hle ((mem_unitFiltration_adicCompletion_iff v).2 ⟨?_, ?_⟩)⟩
      · rw [valued_lc]; exact hc.unit (by omega) hv'
      · rw [valued_lc_sub_one]; exact ((hc.mono (Nat.le_succ k)) v hv').trans hk
  exact ⟨k, fun c hc v hv ↦ hk v ((mem_abvSet hm).2 hv) c hc⟩

end One

section Two

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- Local norms at `v`. -/
abbrev LN (v : Pl F) : Subgroup (v.adicCompletion F)ˣ :=
  (Algebra.normUnits (v.adicCompletion F) (S := v.adicCompletion F ⊗[F] L)).range

/-- `L/F` is unramified at some place above `v`. -/
def Unr (v : Pl F) : Prop :=
  ∃ w : {w : Pl L // w.asIdeal.LiesOver v.asIdeal}, Algebra.IsUnramifiedAt (𝓞 F) w.1.asIdeal

/-- `L` embeds in `F_v`. -/
def Spl (v : Pl F) : Prop := Nonempty (L →ₐ[F] v.adicCompletion F)

/-- The idele norm. -/
abbrev iN : Idl L →* Idl F := (ideleNormMap F L).toMonoidHom

/-- The idele class norm. -/
abbrev cN : Cls L →* Cls F := (ideleClassNormMap F L).toMonoidHom

variable {F L}

theorem pow_mem_LN (v : Pl F) (a : (v.adicCompletion F)ˣ) :
    a ^ Module.finrank F L ∈ LN F L v :=
  Algebra.range_powMonoidHom_le_range_normUnits_baseChange F L _ ⟨a, rfl⟩

/-- Deep units are local norms above `m`. -/
theorem exists_mem_LN {m : ℕ} (hm : m ≠ 0) :
    ∃ k : ℕ, ∀ c : Fˣ, Nr m k (c : F) → ∀ v : Pl F, Abv m v → lc v c ∈ LN F L v := by
  obtain ⟨k, hk⟩ := exists_pow_of_nr (K := F) hm (Module.finrank_pos (R := F) (M := L)).ne'
  refine ⟨k, fun c hc v hv ↦ ?_⟩
  obtain ⟨a, ha⟩ := hk c hc v hv
  rw [← ha]; exact pow_mem_LN v a

theorem mem_LN_of_unr {v : Pl F} (h : Unr F L v) {a : (v.adicCompletion F)ˣ}
    (ha : Valued.v (a : v.adicCompletion F) = 1) : a ∈ LN F L v := by
  obtain ⟨u, hu, -⟩ := exists_unit_preimages_of_isUnramifiedAt F L v a ha h
  exact (mem_range_normUnits_adicCompletion_iff F L v a).2 ⟨u, hu⟩

theorem mem_LN_of_spl {v : Pl F} (h : Spl F L v) (a : (v.adicCompletion F)ˣ) : a ∈ LN F L v := by
  obtain ⟨φ⟩ := h
  obtain ⟨w, hw, φ', -⟩ := exists_algHom_adicCompletion_eq L v φ
  refine mem_range_normUnits_adicCompletion_of_finrank_eq_one F L v ⟨⟨w, hw⟩, ?_⟩ a
  have hb : Function.Bijective φ' := ⟨φ'.toRingHom.injective, fun y ↦ ⟨algebraMap _ _ y, φ'.commutes y⟩⟩
  rw [(AlgEquiv.ofBijective φ' hb).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- `c` is positive under every real embedding. -/
def TPos {K : Type} [Field K] (c : K) : Prop := ∀ σ : K →+* ℝ, 0 < σ c

variable (L) in
/-- `c` is a local norm from `L` at every infinite place. -/
def InfN (c : Fˣ) : Prop := ∀ w : InfinitePlace F, w.ideleInfiniteCoord (pr c) ∈
  (Algebra.normUnits w.Completion (S := w.Completion ⊗[F] L)).range

theorem infN_of_tpos {c : Fˣ} (hc : TPos (c : F)) : InfN L c := fun w ↦ by
  refine Algebra.range_powMonoidHom_le_range_normUnits_baseChange F L w.Completion
    (InfinitePlace.Completion.mem_range_powMonoidHom Module.finrank_pos.ne' _ fun hw ↦ ?_)
  rw [InfinitePlace.ideleInfiniteCoord_unitEmbedding]
  simpa [InfinitePlace.Completion.algebraMap_apply_eq_coe] using
    hc (InfinitePlace.embedding_of_isReal hw)

theorem infN_of_odd (hL : Odd (Module.finrank F L)) (c : Fˣ) : InfN L c := fun w ↦ by
  set a := w.ideleInfiniteCoord (pr c)
  have hp := Algebra.range_powMonoidHom_le_range_normUnits_baseChange F L w.Completion
  have h2 : a ^ 2 ∈ (Algebra.normUnits w.Completion (S := w.Completion ⊗[F] L)).range :=
    hp (InfinitePlace.Completion.mem_range_powMonoidHom Module.finrank_pos.ne' _ fun hw ↦ by
      rw [Units.val_pow_eq_pow_val, map_pow]
      exact (sq_nonneg _).lt_of_ne (pow_ne_zero _ ((map_ne_zero _).2 a.ne_zero)).symm)
  obtain ⟨r, hr⟩ := hL
  have h3 := hp ⟨a, rfl⟩
  rw [powMonoidHom_apply, hr, pow_succ, pow_mul] at h3
  exact (Subgroup.mul_mem_cancel_left _ (pow_mem h2 r)).1 h3

theorem mem_range_iN_of_one {x : Idl F}
    (h : ∀ v : Pl F, v.ideleFiniteCoord x ∈ LN F L v)
    (hi : ∀ w : InfinitePlace F, w.ideleInfiniteCoord x = 1) : x ∈ (iN F L).range :=
  (mem_range_ideleNormMap_iff F L x).2 ⟨h, fun w ↦ by rw [hi]; exact one_mem _⟩

theorem finite_not_unr : {v : Pl F | ¬ Unr F L v}.Finite := by
  refine (Filter.eventually_cofinite.1 (eventually_isUnramifiedAt_liesOver F L)).subset
    fun v hv h ↦ hv ?_
  obtain ⟨w, hw⟩ := exists_above L v
  exact ⟨⟨w, hw⟩, h _⟩

theorem isCyclic_of_prime [IsGalois F L] (hL : (Module.finrank F L).Prime) :
    IsCyclic (L ≃ₐ[F] L) :=
  have : Fact (Module.finrank F L).Prime := ⟨hL⟩
  isCyclic_of_prime_card (p := Module.finrank F L) (IsGalois.card_aut_eq_finrank F L)

theorem isAbelianGalois_of_isCyclic [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] :
    IsAbelianGalois F L :=
  { is_comm := ⟨fun x y ↦ (IsCyclic.commGroup (α := L ≃ₐ[F] L)).mul_comm x y⟩ }

theorem hasse [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)] {c : Fˣ}
    (hL : InfN L c) (h : ∀ v : Pl F, lc v c ∈ LN F L v) :
    ∃ a : Lˣ, Algebra.normUnits F a = c :=
  (cyclicHasseNorm F L c).2 ((mem_range_ideleNormMap_iff F L _).2
    ⟨fun v ↦ by rw [coord_pr]; exact h v, hL⟩)

theorem index_cN [IsAbelianGalois F L] : (cN F L).range.index = Module.finrank F L :=
  card_ideleClassNormQuotient F L

theorem coord_iN_eq_one {v : Pl F} {x : Idl L}
    (h : ∀ w : Pl L, w.asIdeal.LiesOver v.asIdeal → w.ideleFiniteCoord x = 1) :
    v.ideleFiniteCoord (iN F L x) = 1 := by
  change v.ideleFiniteCoord (ideleNormMap F L x) = 1
  rw [ideleFiniteCoord_ideleNormMap]
  exact finprod_eq_one_of_forall_eq_one fun w ↦ by rw [h w.1 w.2, map_one]

theorem coord_iN_congr {v : Pl F} {x y : Idl L}
    (h : ∀ w : Pl L, w.asIdeal.LiesOver v.asIdeal → w.ideleFiniteCoord x = w.ideleFiniteCoord y) :
    v.ideleFiniteCoord (iN F L x) = v.ideleFiniteCoord (iN F L y) := by
  change v.ideleFiniteCoord (ideleNormMap F L x) = v.ideleFiniteCoord (ideleNormMap F L y)
  rw [ideleFiniteCoord_ideleNormMap, ideleFiniteCoord_ideleNormMap]
  exact finprod_congr fun w ↦ by rw [h w.1 w.2]

theorem iN_pr (a : Lˣ) : iN F L (pr a) = pr (Algebra.normUnits F a) :=
  ideleNormMap_unitEmbedding F L a

theorem exists_of_cN {x : Idl F} (h : (x : Cls F) ∈ (cN F L).range) :
    ∃ (b : Fˣ) (j : Idl L), x = pr b * iN F L j := by
  obtain ⟨c, hc⟩ := h
  induction c using QuotientGroup.induction_on with
  | H j =>
    change ideleClassNormMap F L j = _ at hc
    rw [ideleClassNormMap_mk] at hc
    obtain ⟨b, hb⟩ := QuotientGroup.eq_iff_div_mem.1 hc.symm
    exact ⟨b, j, by rw [show pr b = _ from hb]; exact (div_mul_cancel _ _).symm⟩

/-- Correcting by a global element so that the idele norm is close to `1` above `m`. -/
theorem exists_corr {m : ℕ} (hm : m ≠ 0) (k : ℕ) (j : Idl L) :
    ∃ e : Lˣ, ∀ v : Pl F, Abv m v →
      Valued.v ((v.ideleFiniteCoord (iN F L (pr e * j))⁻¹ : v.adicCompletion F) - 1) ≤
        vl v (m : F) ^ k := by
  classical
  obtain ⟨𝔪, -, -, h𝔪⟩ := exists_modulus (K := F) hm k
  obtain ⟨𝔫, h𝔫⟩ := exists_ideleCongruenceSubgroup_le_of_isOpen
    ((ideleCongruenceSubgroup 𝔪).comap (iN F L))
    ((isOpen_ideleCongruenceSubgroup 𝔪).preimage (continuous_ideleNormMap F L))
  obtain ⟨𝔫', -, -, h𝔫'⟩ := exists_modulus (K := L) hm 1
  obtain ⟨e, he⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup (𝔫.lcm 𝔫') (j)
  obtain ⟨y, -, -, hy, -, hyi⟩ := exists_restrict (pr e * j) (abvSet L m)
  have hy2 : y ∈ ideleCongruenceSubgroup 𝔫 := by
    refine ⟨fun v _ ↦ ?_, fun v hv ↦ ?_, fun w _ ↦ ?_⟩
    · rw [hy]; split_ifs with h
      · exact ideleCongrOneSubgroup.valued_ideleFiniteCoord_eq_one he
          ((h𝔫' v ((mem_abvSet hm).1 h)).1.trans (Modulus.dvd_iff.1 (Modulus.dvd_lcm_right 𝔫 𝔫')).1)
      · simp
    · rw [hy]; split_ifs with h
      · exact (ideleCongrOneSubgroup_antitone (Modulus.dvd_lcm_left 𝔫 𝔫') he).1 v hv
      · simp
    · rw [hyi]; simp
  have hy3 : (iN F L y)⁻¹ ∈ ideleCongruenceSubgroup 𝔪 := inv_mem (h𝔫 hy2)
  refine ⟨e, fun v hv ↦ ?_⟩
  rw [map_inv, ← coord_iN_congr (x := y) fun w hw ↦ ?_]
  rw [← map_inv]
  · exact (ideleCongruenceSubgroup.valued_ideleFiniteCoord_sub_one_le hy3).trans (h𝔪 v hv).2
  · rw [hy, if_pos ((mem_abvSet hm).2 ((abv_liesOver v w).2 hv))]

end Two

/-! ### The group-theoretic core -/

theorem core_group {G H : Type*} [Group G] [Group H] (f : H →* G) (A : Subgroup G)
    (B : Subgroup H) (hB : B.index.Prime) (hBA : B.map f ≤ A) (hne : ¬ f.range ≤ A) {x : H}
    (hx : f x ∈ A) : x ∈ B := by
  have hle : B ≤ A.comap f := Subgroup.map_le_iff_le_comap.1 hBA
  rcases (Nat.dvd_prime hB).1 (Subgroup.index_dvd_of_le hle) with h | h
  · refine absurd ?_ hne
    rintro _ ⟨y, rfl⟩
    exact (Subgroup.index_eq_one.1 h ▸ Subgroup.mem_top y : y ∈ A.comap f)
  · have : (A.comap f).FiniteIndex := ⟨h ▸ hB.ne_zero⟩
    rwa [Subgroup.eq_of_index_dvd_index hle (h ▸ dvd_rfl)]

theorem grp_aux {G : Type} [CommGroup G] (z y i t : G) : z * y / (i / t) = z / (i / y) * t := by
  simp only [div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, mul_comm, mul_left_comm]

/-! ### The binorm theorem -/

section Main

variable {F K M E : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [Field M] [NumberField M] [Algebra F M] [Field E] [NumberField E] [Algebra F E]
  [Algebra K E] [Algebra M E] [IsScalarTower F K E] [IsScalarTower F M E]

variable (K) in
/-- The places outside `m` where `c` need not be a local norm from `K`. -/
def bad (m : ℕ) (c : Fˣ) : Finset (Pl F) :=
  open Classical in ((finite_not_unr (F := F) (L := K)).union
    (finite_not_unit c.ne_zero)).toFinset.filter fun v ↦ ¬ Abv m v

theorem mem_bad {m : ℕ} {c : Fˣ} {v : Pl F} :
    v ∈ bad K m c ↔ ¬ Abv m v ∧ ¬ (Unr F K v ∧ vl v (c : F) = 1) := by
  simp only [bad, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq]
  tauto

theorem cN_comp (x : Cls E) : cN F M (cN M E x) = cN F E x :=
  DFunLike.congr_fun (ideleClassNormMap_comp F M E) x

theorem cN_comp' (x : Cls E) : cN F K (cN K E x) = cN F E x :=
  DFunLike.congr_fun (ideleClassNormMap_comp F K E) x

/-- **Binorm principle.** -/
theorem binorm [IsAbelianGalois F K] [IsGalois F M] [IsAbelianGalois M E] {m k : ℕ}
    (hm : m ≠ 0) (hK : (Module.finrank F K).Prime)
    (hE : (Module.finrank M E).Prime) (hne : IsEmpty (K →ₐ[F] M))
    {c : Fˣ} (hinf : InfN K c) (hc : ∀ v : Pl F, Abv m v → lc v c ∈ LN F K v)
    (hg : ∀ v ∈ bad K m c, Spl F M v) :
    ∃ (a : Kˣ) (b : Mˣ), Algebra.normUnits F a * Algebra.normUnits F b = c ∧ Nr m k (b : M) := by
  classical
  have := isCyclic_of_prime hK
  let T : Finset (Pl F) := bad K m c
  have hgood : ∀ v, ¬ Abv m v → v ∉ T → Unr F K v ∧ vl v (c : F) = 1 := fun v hv hvT ↦ by
    by_contra h; exact hvT (mem_bad.2 ⟨hv, h⟩)
  obtain ⟨y, z, hyz, hy, hz, hyi⟩ := exists_restrict (pr c) T
  have hzK : z ∈ (iN F K).range := (mem_range_ideleNormMap_iff F K z).2 ⟨fun v ↦ by
    rw [hz]; split_ifs with hvT
    · exact one_mem _
    rw [coord_pr]
    by_cases hv : Abv m v
    · exact hc v hv
    · exact mem_LN_of_unr (hgood v hv hvT).1 (by rw [valued_lc]; exact (hgood v hv hvT).2), fun w ↦ by
    have := hinf w
    rwa [← hyz, map_mul, hyi, mul_one] at this⟩
  obtain ⟨i0, hi0⟩ : y ∈ (iN F M).range := mem_range_iN_of_one (fun v ↦ by
    rw [hy]; split_ifs with hvT
    · exact mem_LN_of_spl (hg v hvT) _
    · exact one_mem _) hyi
  let TM : Finset (Pl M) := (primesAbove_finite (𝓞 F) (𝓞 M) T.finite_toSet).toFinset
  have hTM : ∀ w : Pl M, w ∈ TM ↔ w.under (𝓞 F) ∈ T := fun w ↦ by
    simp [TM, mem_primesAbove_iff]
  obtain ⟨i, -, -, hi, -, hii⟩ := exists_restrict i0 TM
  have hi1 : ∀ v : Pl F, v ∉ T → ∀ w : Pl M, w.asIdeal.LiesOver v.asIdeal →
      w.ideleFiniteCoord i = 1 := fun v hv w hw ↦ by
    rw [hi, if_neg (by rwa [hTM, under_eq_iff_liesOver.2 hw])]
  have hiy : ∀ v : Pl F, v.ideleFiniteCoord (iN F M i) = v.ideleFiniteCoord y := fun v ↦ by
    by_cases hv : v ∈ T
    · rw [← hi0]
      exact coord_iN_congr fun w hw ↦ by
        rw [hi, if_pos (by rwa [hTM, under_eq_iff_liesOver.2 hw])]
    · rw [coord_iN_eq_one (hi1 v hv), hy, if_neg hv]
  have hcls : ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] (x : Idl F),
      x ∈ (iN F L).range → (x : Cls F) ∈ (cN F L).range := by
    rintro L _ _ _ _ ⟨x, rfl⟩
    exact ⟨x, ideleClassNormMap_mk x⟩
  have hdiff0 : iN F M i / y ∈ (iN F K).range :=
    mem_range_iN_of_one (fun v ↦ by rw [map_div, hiy, div_self']; exact one_mem _)
      fun w ↦ by
        rw [map_div, hyi, div_one]
        change w.ideleInfiniteCoord (ideleNormMap F M i) = 1
        rw [ideleInfiniteCoord_ideleNormMap]
        exact finprod_eq_one_of_forall_eq_one fun u ↦ by rw [hii, map_one]
  have hdiff : ((iN F M i / y : Idl F) : Cls F) ∈ (cN F K).range := hcls K _ hdiff0
  have hyK : (y : Cls F) ∈ (cN F K).range := by
    have h1 : ((pr c : Idl F) : Cls F) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨c, rfl⟩
    rw [← hyz, QuotientGroup.mk_mul, mul_eq_one_iff_eq_inv'] at h1
    rw [h1]; exact inv_mem (hcls K z hzK)
  have hiK : cN F M (i : Cls M) ∈ (cN F K).range := by
    change ideleClassNormMap F M (i : Cls M) ∈ _
    rw [ideleClassNormMap_mk]
    have := mul_mem hdiff hyK
    rwa [← QuotientGroup.mk_mul, div_mul_cancel] at this
  have hiE : (i : Cls M) ∈ (cN M E).range := by
    refine core_group (cN F M) (cN F K).range (cN M E).range (by rw [index_cN]; exact hE) ?_
      (fun h ↦ hne.false ((range_ideleClassNormMap_le_iff_nonempty_algHom M K).1 h).some) hiK
    rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨_, (cN_comp' e).trans (cN_comp e).symm⟩
  obtain ⟨b, j, hbj⟩ := exists_of_cN hiE
  obtain ⟨e, he⟩ := exists_corr (F := M) hm k j
  obtain ⟨b', hb'⟩ : ∃ b', b' = b / Algebra.normUnits M e := ⟨_, rfl⟩
  have hb'i : pr b' = i / iN M E (pr e * j) := by
    rw [hb', map_div, ← iN_pr, hbj, map_mul, mul_comm (iN M E (pr e)), div_mul_eq_div_div,
      mul_div_cancel_right]
  have hnr : Nr m k (b' : M) := fun w hw ↦ by
    have hwT : w.under (𝓞 F) ∉ T := fun h ↦ (mem_bad.1 h).1 ((abv_under w).2 hw)
    rw [← valued_lc_sub_one, ← coord_pr, hb'i, map_div, hi1 _ hwT w inferInstance, one_div]
    rw [← map_inv]; exact he w hw
  obtain ⟨a, ha⟩ : ∃ a : Kˣ, Algebra.normUnits F a = c / Algebra.normUnits F b' := by
    refine (cyclicHasseNorm F K _).2 ?_
    have e1 : pr (c / Algebra.normUnits F b') =
        z / (iN F M i / y) * iN F M (iN M E (pr e * j)) := by
      rw [map_div, ← iN_pr, hb'i, map_div, ← hyz, grp_aux]
    have e3 : iN F M (iN M E (pr e * j)) = iN F K (iN K E (pr e * j)) :=
      (DFunLike.congr_fun (ideleNormMap_comp F M E) _).trans
        (DFunLike.congr_fun (ideleNormMap_comp F K E) _).symm
    change pr _ ∈ (iN F K).range
    rw [e1, e3]
    exact mul_mem (div_mem hzK hdiff0) ⟨_, rfl⟩
  exact ⟨a, b', by rw [ha, div_mul_cancel], hnr⟩

end Main

end

end KernelCore.MN
end
