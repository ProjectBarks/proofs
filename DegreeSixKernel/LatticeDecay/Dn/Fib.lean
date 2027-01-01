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
public import DegreeSixKernel.LatticeDecay.Dn.IdeleApprox
public import DegreeSixKernel.LatticeDecay.Dn.Bez
public import DegreeSixKernel.LatticeDecay.Dn.Place
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-!
Weighted prime sums and the number of places of prime norm in an extension above a given place.
-/

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

noncomputable section

namespace LatticeDecay.Dn

open NumberField IsDedekindDomain Filter Polynomial Module
open scoped Topology
open Classical

/-! ### Weighted sums -/

section Weighted

variable {K : Type} [Field K] [NumberField K]

/-- `∑_v f(v) N(v)^{-s}`. -/
def ws (f : Plc K → ℝ) (s : ℝ) : ℝ := ∑' v, f v * zw s v

/-- `f` is bounded. -/
def Bdd (f : Plc K → ℝ) : Prop := ∃ C : ℝ, ∀ v, |f v| ≤ C

/-- The indicator of a set. -/
def ind (A : Set (Plc K)) (v : Plc K) : ℝ := if v ∈ A then 1 else 0

variable {f g : Plc K → ℝ} {s : ℝ}

theorem Bdd.summable (hf : Bdd f) (hs : 1 < s) : Summable fun v => f v * zw s v := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_norm_bounded ((summable_zw (K := K) hs).mul_left C) fun v => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zw_nonneg s v)]
  exact mul_le_mul_of_nonneg_right (hC v) (zw_nonneg s v)

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd fun v => f v + g v :=
  let ⟨C, hC⟩ := hf; let ⟨D, hD⟩ := hg
  ⟨C + D, fun v => (abs_add_le _ _).trans (add_le_add (hC v) (hD v))⟩

theorem Bdd.smul (a : ℝ) (hf : Bdd f) : Bdd fun v => a * f v :=
  let ⟨C, hC⟩ := hf; ⟨|a| * C, fun v => by rw [abs_mul]; gcongr; exact hC v⟩

theorem Bdd.const (a : ℝ) : Bdd (K := K) fun _ => a := ⟨|a|, fun _ => le_rfl⟩

theorem bdd_ind (A : Set (Plc K)) : Bdd (ind A) := ⟨1, fun v => by unfold ind; split_ifs <;> simp⟩

theorem Bdd.sum {ι : Type} (I : Finset ι) {f : ι → Plc K → ℝ} (h : ∀ i ∈ I, Bdd (f i)) :
    Bdd fun v => ∑ i ∈ I, f i v := by
  induction I using Finset.induction_on with
  | empty => simpa using Bdd.const (K := K) 0
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ws_add (hf : Bdd f) (hg : Bdd g) (hs : 1 < s) :
    ws (fun v => f v + g v) s = ws f s + ws g s := by
  simp only [ws, add_mul]; exact (hf.summable hs).tsum_add (hg.summable hs)

theorem ws_smul (a : ℝ) (f : Plc K → ℝ) (s : ℝ) : ws (fun v => a * f v) s = a * ws f s := by
  simp only [ws, mul_assoc, tsum_mul_left]

theorem ws_sum {ι : Type} (I : Finset ι) {f : ι → Plc K → ℝ} (h : ∀ i ∈ I, Bdd (f i))
    (hs : 1 < s) : ws (fun v => ∑ i ∈ I, f i v) s = ∑ i ∈ I, ws (f i) s := by
  simp only [ws, Finset.sum_mul]; exact Summable.tsum_finsetSum fun i hi => (h i hi).summable hs

theorem ws_le_ws (hf : Bdd f) (hg : Bdd g) (h : ∀ v, f v ≤ g v) (hs : 1 < s) : ws f s ≤ ws g s :=
  (hf.summable hs).tsum_le_tsum (fun v => mul_le_mul_of_nonneg_right (h v) (zw_nonneg s v))
    (hg.summable hs)

theorem ws_ind (A : Set (Plc K)) (s : ℝ) : ws (ind A) s = zs A s := by
  rw [zs_eq]; refine tsum_congr fun v => ?_
  unfold ind; rw [Set.indicator_apply]; split_ifs <;> simp

theorem ws_const (a : ℝ) (s : ℝ) : ws (K := K) (fun _ => a) s = a * zall K s := by
  rw [zall, ← ws_ind, ← ws_smul]; congr 1; funext v; simp [ind]

/-- `ws f s = a log (1/(s-1)) + O(1)`. -/
def Mean (a : ℝ) (f : Plc K → ℝ) : Prop :=
  Bdd f ∧ ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |ws f s - a * lam s| ≤ C

theorem Mean.add {a b : ℝ} (hf : Mean a f) (hg : Mean b g) : Mean (a + b) fun v => f v + g v := by
  obtain ⟨hf, C, hC⟩ := hf; obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.add hg, C + D, ?_⟩
  filter_upwards [hC, hD, self_mem_nhdsWithin] with s h1 h2 hs
  rw [ws_add hf hg hs, abs_le] at *
  constructor <;> linarith

theorem Mean.smul {a : ℝ} (b : ℝ) (hf : Mean a f) : Mean (b * a) fun v => b * f v := by
  obtain ⟨hf, C, hC⟩ := hf
  refine ⟨hf.smul b, |b| * C, hC.mono fun s h => ?_⟩
  rw [ws_smul, mul_assoc, ← mul_sub, abs_mul]; gcongr

theorem Mean.congr {a b : ℝ} (hf : Mean a f) (hab : a = b) (h : ∀ v, f v = g v) : Mean b g :=
  hab ▸ funext h ▸ hf

theorem Mean.sum {ι : Type} (I : Finset ι) {a : ι → ℝ} {f : ι → Plc K → ℝ}
    (h : ∀ i ∈ I, Mean (a i) (f i)) : Mean (∑ i ∈ I, a i) fun v => ∑ i ∈ I, f i v := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using Bdd.const (K := K) 0, 0, Eventually.of_forall fun s => by simp [ws]⟩
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mean_const (a : ℝ) : Mean (K := K) a fun _ => a := by
  obtain ⟨C, hC⟩ := exists_abs_zall_sub_lam_le K
  refine ⟨Bdd.const a, |a| * C, hC.mono fun s h => ?_⟩
  rw [ws_const, ← mul_sub, abs_mul]; gcongr

/-- Two bounded functions that differ on a finite set have the same mean. -/
theorem Mean.of_eq_off {a : ℝ} (hf : Mean a f) (hg : Bdd g) (T : Finset (Plc K))
    (h : ∀ v, v ∉ T → f v = g v) : Mean a g := by
  obtain ⟨⟨D, hD⟩, C, hC⟩ := hf
  obtain ⟨E, hE⟩ := hg
  set G := max (D + E) 0
  have hdiff : Bdd fun v => G * ind (T : Set (Plc K)) v := (bdd_ind _).smul _
  refine ⟨⟨E, hE⟩, C + G * T.card, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s h1 (hs : 1 < s)
  have hb : ∀ (f g : Plc K → ℝ), Bdd f → Bdd g → (∀ v, g v - f v ≤ G) →
      (∀ v, v ∉ T → f v = g v) → ws g s ≤ ws f s + G * T.card := by
    intro f g hf hg hle heq
    have h2 := ws_le_ws hg (hf.add hdiff) (fun v => by
      unfold ind
      split_ifs with hv
      · linarith [hle v]
      · simp [heq v hv]) hs
    rw [ws_add hf hdiff hs, ws_smul, ws_ind] at h2
    have := mul_le_mul_of_nonneg_left (zs_finset_le T (s := s) (by linarith))
      (le_max_right (D + E) 0)
    linarith
  have hG : D + E ≤ G := le_max_left _ _
  have h4 := hb f g ⟨D, hD⟩ ⟨E, hE⟩
    (fun v => by linarith [(abs_le.1 (hD v)).1, (abs_le.1 (hE v)).2]) h
  have h5 := hb g f ⟨E, hE⟩ ⟨D, hD⟩
    (fun v => by linarith [(abs_le.1 (hD v)).2, (abs_le.1 (hE v)).1]) fun v hv => (h v hv).symm
  rw [abs_le] at *; constructor <;> linarith

/-- The places whose norm is not prime contribute boundedly. -/
theorem zs_le_prime_add (A : Set (Plc K)) (hs : 1 < s) :
    zs A s ≤ zs {v ∈ A | (Ideal.absNorm v.asIdeal).Prime} s + 2 * finrank ℚ K := by
  have h := zs_le_add_sum A {v ∈ A | (Ideal.absNorm v.asIdeal).Prime} {()}
    (fun _ => TauCeti.higherDegreePrimes K) (fun v hv => by
      by_cases hp : (Ideal.absNorm v.asIdeal).Prime
      · exact Or.inl ⟨hv, hp⟩
      · exact Or.inr ⟨(), by simp, TauCeti.mem_higherDegreePrimes_iff_not_prime_absNorm.2 hp⟩) hs
  rw [Finset.sum_singleton] at h
  have := TauCeti.primeIdealZetaSum_higherDegreePrimes_le (K := K) hs.le
  unfold zs at *; linarith

end Weighted

/-! ### Places above a place -/

section Above

variable {K : Type} [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L]

/-- The places of `L` above `v`. -/
def above (v : Plc K) : Finset (Plc L) :=
  (Ideal.finite_factors (I := v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)))
    (fun h => v.ne_bot ((Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))).1 h))).toFinset

variable {L}

theorem mem_above {v : Plc K} {w : Plc L} : w ∈ above L v ↔ w.under (𝓞 K) = v := by
  rw [above, Set.Finite.mem_toFinset]
  change w.asIdeal ∣ _ ↔ _
  rw [← Ideal.liesOver_iff_dvd_map w.isPrime.ne_top, Ideal.liesOver_iff,
    HeightOneSpectrum.ext_iff, eq_comm]
  rfl

theorem mem_under {w : Plc L} {a : 𝓞 K} :
    a ∈ (w.under (𝓞 K)).asIdeal ↔ algebraMap (𝓞 K) (𝓞 L) a ∈ w.asIdeal := Iff.rfl

theorem card_above_le (v : Plc K) : (above L v).card ≤ finrank K L := by
  have h := v.encard_setOf_under_eq_le_finrank (E := L)
  rw [show {P : Plc L | P.under (𝓞 K) = v} = (above L v : Set (Plc L)) by ext; simp [mem_above],
    Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

theorem absNorm_eq_of_prime {w : Plc L} (hw : (Ideal.absNorm w.asIdeal).Prime) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [← Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal] at hw ⊢
  rw [((Nat.Prime.pow_eq_iff hw).1 rfl).2, pow_one]

variable (L) in
/-- The places of prime norm above `v`. -/
def deg1 (v : Plc K) : Finset (Plc L) := (above L v).filter fun w => (Ideal.absNorm w.asIdeal).Prime

variable (L) in
/-- Their number. -/
def r1 (v : Plc K) : ℝ := (deg1 L v).card

theorem r1_nonneg (v : Plc K) : 0 ≤ r1 L v := Nat.cast_nonneg _

theorem r1_le (v : Plc K) : r1 L v ≤ finrank K L := by
  unfold r1; exact_mod_cast (Finset.card_filter_le _ _).trans (card_above_le v)

theorem bdd_r1 : Bdd (r1 (K := K) L) :=
  ⟨finrank K L, fun v => by rw [abs_of_nonneg (r1_nonneg v)]; exact r1_le v⟩

theorem bdd_r1_ind (A : Set (Plc K)) : Bdd fun v => r1 L v * ind A v :=
  ⟨finrank K L, fun v => by
    dsimp only; unfold ind; split_ifs
    · rw [mul_one, abs_of_nonneg (r1_nonneg v)]; exact r1_le v
    · simp⟩

theorem sum_r1 (A : Set (Plc K)) (s : ℝ) (F : Finset (Plc K)) :
    ∑ v ∈ F, r1 L v * ind A v * zw s v =
      ∑ w ∈ (F.filter (· ∈ A)).biUnion (deg1 L), zw s w := by
  rw [Finset.sum_biUnion, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold ind; split_ifs
    · rw [Finset.sum_congr rfl fun w hw => show zw s w = zw s v by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
        rw [zw, zw, absNorm_eq_of_prime (K := K) h2, mem_above.1 h1]]
      simp [r1]
    · simp
  · intro v _ v' _ hne
    exact Finset.disjoint_left.2 fun w h h' => hne ((mem_above.1 (Finset.mem_filter.1 h).1).symm.trans
      (mem_above.1 (Finset.mem_filter.1 h').1))

/-- Summing the fibre sizes over `A` is summing over the places of prime norm above `A`. -/
theorem ws_r1 (A : Set (Plc K)) {s : ℝ} (hs : 1 < s) :
    ws (fun v => r1 L v * ind A v) s =
      zs {w ∈ {w : Plc L | w.under (𝓞 K) ∈ A} | (Ideal.absNorm w.asIdeal).Prime} s := by
  set B := {w ∈ {w : Plc L | w.under (𝓞 K) ∈ A} | (Ideal.absNorm w.asIdeal).Prime}
  have hnn : ∀ v, 0 ≤ r1 L v * ind A v * zw s v := fun v =>
    mul_nonneg (mul_nonneg (r1_nonneg v) (by unfold ind; split_ifs <;> simp)) (zw_nonneg s v)
  refine le_antisymm (Real.tsum_le_of_sum_le hnn fun F => ?_) ?_
  · rw [sum_r1]
    refine sum_zw_le_zs (fun w hw => ?_) hs
    obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    exact ⟨show w.under (𝓞 K) ∈ A by rw [mem_above.1 h1]; exact (Finset.mem_filter.1 hv).2, h2⟩
  · rw [zs_eq]
    refine Real.tsum_le_of_sum_le (fun w => Set.indicator_nonneg (fun w _ => zw_nonneg s w) w)
      fun G => ?_
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    refine le_trans ?_ (((bdd_r1_ind (L := L) A).summable hs).sum_le_tsum
      (G.image fun w => w.under (𝓞 K)) fun v _ => hnn v)
    rw [sum_r1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => zw_nonneg s w
    obtain ⟨hwG, hwA, hwp⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hwG, hwA⟩,
      Finset.mem_filter.2 ⟨mem_above.2 rfl, hwp⟩⟩

theorem le_zs_above (A : Set (Plc K)) {s : ℝ} (hs : 1 < s) :
    ws (fun v => r1 L v * ind A v) s ≤ zs {w : Plc L | w.under (𝓞 K) ∈ A} s :=
  (ws_r1 A hs).le.trans (zs_mono (fun _ h => And.left h) hs)

variable (K L) in
/-- The fibre sizes have mean one. -/
theorem mean_r1 : Mean 1 (r1 (K := K) L) := by
  obtain ⟨C, hC⟩ := exists_abs_zall_sub_lam_le L
  refine ⟨bdd_r1, C + 2 * finrank ℚ L, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s h (hs : 1 < s)
  have e : ws (r1 (K := K) L) s = ws (fun v : Plc K => r1 L v * ind Set.univ v) s := by simp [ind]
  rw [e, ws_r1 (K := K) _ hs, show {w : Plc L | w.under (𝓞 K) ∈ (Set.univ : Set (Plc K))} = Set.univ
    from rfl]
  have h1 := zs_le_prime_add (Set.univ : Set (Plc L)) hs
  have h2 := zs_le_zall {w ∈ (Set.univ : Set (Plc L)) | (Ideal.absNorm w.asIdeal).Prime} hs
  rw [abs_le] at *; constructor <;> linarith

/-! ### Residue maps -/

theorem under_place {p : ℕ} [Fact p.Prime] (ψ : Res L p) :
    (Res.place ψ).under (𝓞 K) = Res.place (res K ψ) := rfl

theorem r1_eq_fib {p : ℕ} [Fact p.Prime] (φ : Res K p) : r1 L (Res.place φ) = fib L φ := by
  rw [r1, ← Nat.card_eq_finsetCard, fib]
  congr 1
  refine (Nat.card_congr (Equiv.ofBijective (fun ψ : {ψ : Res L p // res K ψ = φ} =>
    (⟨Res.place ψ.1, Finset.mem_filter.2 ⟨mem_above.2 (by rw [under_place, ψ.2]),
      (Res.absNorm_place ψ.1).symm ▸ Fact.out⟩⟩ : deg1 L (Res.place φ))) ⟨?_, ?_⟩)).symm
  · exact fun a b h => Subtype.ext (Res.place_injective (congrArg Subtype.val h))
  · rintro ⟨w, hw⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    have h3 := absNorm_eq_of_prime (K := K) h2
    rw [mem_above.1 h1, Res.absNorm_place] at h3
    obtain ⟨ψ, rfl⟩ := exists_res_place w h3
    exact ⟨⟨ψ, Res.place_injective (mem_above.1 h1)⟩, rfl⟩

theorem r1_eq_zero {v : Plc K} (hv : ¬ (Ideal.absNorm v.asIdeal).Prime) : r1 L v = 0 := by
  rw [r1, Nat.cast_eq_zero, Finset.card_eq_zero, deg1, Finset.filter_eq_empty_iff]
  intro w hw hp
  exact hv (by rwa [← mem_above.1 hw, ← absNorm_eq_of_prime hp])

end Above

end LatticeDecay.Dn

end
end
