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

public import OddDegreeKernel.AbelianQuotients.Trans
public import OddDegreeKernel.AbelianQuotients.Int
public import OddDegreeKernel.AbelianQuotients.Cyc
import all OddDegreeKernel.AbelianQuotients.Trans
import all OddDegreeKernel.AbelianQuotients.Int
import all OddDegreeKernel.AbelianQuotients.Cyc

/-! Continuity of abelian quotients. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace Inputs.AM

open NumberField IsDedekindDomain WithZero TensorProduct OddDegreeKernel Inputs Inputs.MN Inputs.DT LayerPart.Ord LayerPart.Ap
open scoped commutatorElement

noncomputable section

variable {Z : Setup}

/-! ### Norms from the compositum -/

/-- A deep norm preimage in the compositum. -/
theorem exists_pre {K L E : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsCyclic (K ≃ₐ[ℚ] K)] [Field L] [NumberField L] [Field E] [NumberField E] [Algebra K E]
    [Algebra L E] (hE : Gen K L E) (hodd : Odd (Module.finrank ℚ K)) {m : ℕ} (hm : m ≠ 0)
    (hunr : ∀ w : Pl L, ¬ Abv m w → Unr L E w) (k : ℕ) :
    ∃ j : ℕ, ∀ d q : L, Nr m j (d * q ^ Module.finrank L E) → d ≠ 0 → q ≠ 0 →
      (∀ w : Pl L, ¬ Abv m w → vl w d = 1) →
      ∃ z : E, Algebra.norm L z = d * q ^ Module.finrank L E ∧ Nr m k z := by
  have := hE.isGalois ℚ
  have := hE.isCyclic ℚ
  obtain ⟨C⟩ := nonempty_cyc L E
  obtain ⟨b, hb⟩ := C.adjust hm
  obtain ⟨j, hj⟩ := exists_mem_LN (F := L) (L := E) hm
  refine ⟨j + (b + k + 1), fun d q h hd hq hu ↦ ?_⟩
  let c : Lˣ := Units.mk0 d hd * Units.mk0 q hq ^ Module.finrank L E
  have hc : (c : L) = d * q ^ Module.finrank L E := rfl
  obtain ⟨α, hα⟩ := hasse (hodd.of_dvd_nat (hE.dvd ℚ)) (c := c) fun w ↦ by
    by_cases hw : Abv m w
    · exact hj c (h.mono (Nat.le_add_right _ _)) w hw
    · have e : lc w c = lc w (Units.mk0 d hd) * lc w (Units.mk0 q hq) ^ Module.finrank L E := by
        simp only [c, lc, map_mul, map_pow]
      rw [e]
      exact mul_mem (mem_LN_of_unr (hunr w hw) (by rw [valued_lc]; exact hu w hw))
        (pow_mem_LN w _)
  exact hb k α _ (congrArg Units.val hα) (h.mono (Nat.le_add_left _ _))

/-- The facts on composita with `K` used below. -/
structure CompFacts (K : Type) [Field K] [NumberField K] (Δ : ℕ) (T : Finset Place) : Prop where
  unr : ∀ (L E : Type) [Field L] [NumberField L] [Field E] [NumberField E] [Algebra K E]
    [Algebra L E], Gen K L E → ∀ w : Pl L, ¬ Abv Δ w → Unr L E w
  disj : ∀ (L E : Type) [Field L] [NumberField L] (pb : PowerBasis ℚ L) [Field E]
    [NumberField E] [Algebra K E] [Algebra L E], Gen K L E →
    (∀ v ∈ T, SplAt (minpoly ℚ pb.gen) v) → Module.finrank L E = Module.finrank ℚ K

theorem vl_eq_one_of_at {L : Type} [Field L] [NumberField L] (f : L →ₐ[ℚ] Z.D) {y : L}
    {w : Pl L} (hy : y ≠ 0) (h : At (w.under (𝓞 ℚ)) (f y)) (h' : At (w.under (𝓞 ℚ)) (f y)⁻¹) :
    vl w y = 1 := by
  have hw : Abv (modV {w.under (𝓞 ℚ)}) w := (abv_under (K := ℚ) w).1 (abv_modV.2 (by simp))
  have key : ∀ x : L, At (w.under (𝓞 ℚ)) (f x) → vl w x ≤ 1 := fun x hx ↦
    (sm_of_at f (V := {w.under (𝓞 ℚ)}) (by simpa using hx)).le_one hw
  have h1 := key y h
  have h2 := key y⁻¹ (by rwa [map_inv₀])

  rw [map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 (vl_ne_zero w hy))).1 h2)

/-! ### The kernel of a character -/

variable {F : Subgroup Z.G} {B : Type} [CommGroup B] (χ : F →* B)

/-- The kernel of `χ` inside `G`. -/
def kerG : Subgroup Z.G := χ.ker.map F.subtype

theorem mem_kerG {g : F} : (g : Z.G) ∈ kerG χ ↔ χ g = 1 :=
  ⟨fun ⟨_, h, e⟩ ↦ Subtype.ext e ▸ h, fun h ↦ ⟨g, h, rfl⟩⟩

theorem cm_mem_kerG {a b : Z.G} (ha : a ∈ F) (hb : b ∈ F) : ⁅a, b⁆ ∈ kerG χ :=
  (mem_kerG χ (g := ⁅(⟨a, ha⟩ : F), ⟨b, hb⟩⁆)).2 (by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm])

theorem pow_mem_kerG {a : Z.G} (ha : a ∈ F) {r : ℕ} (hr : Nat.card B ∣ r) : a ^ r ∈ kerG χ :=
  (mem_kerG χ (g := (⟨a, ha⟩ : F) ^ r)).2 (by
    obtain ⟨t, rfl⟩ := hr
    rw [map_pow, pow_mul, pow_card_eq_one', one_pow])

theorem nearRam_iff {n : ℕ} {g : Z.G} :
    Z.NearRam n g ↔ ∀ v, Z.Ram v → g ∈ FG Z v (ordN v n) := Iff.rfl

theorem mem_of_deep {n : ℕ} (hn : n ≠ 0) (hF : ∀ g, g ∈ F ↔ Z.NearRam n g) {k : ℕ}
    (hk : n ≤ k) {g : Z.G} (h : ∀ v, Z.Ram v → g ∈ FG Z v k) : g ∈ F :=
  (hF g).2 (nearRam_iff.2 fun v hv ↦ FG_anti ((Nat.factorization_lt _ hn).le.trans hk) (h v hv))

open Classical in
/-- Moving `g` by an element of `N` so that it is deep on `S.V` and integral elsewhere. -/
theorem exists_normalize (hO : OrderApi Z) {S : Md} {k : ℕ} {N : Subgroup Z.G}
    (hN : ∀ a b : Z.G, (∀ v, Z.Ram v → a ∈ FG Z v k) → (∀ v, Z.Ram v → b ∈ FG Z v k) →
      ⁅a, b⁆ ∈ N) (g : Z.G) {c : ℕ} (hg : ∀ v, Z.Ram v → g ∈ FG Z v c) :
    ∃ z ∈ N, (S.F Z).nr c (val (g * z)) ∧ ∀ v ∉ S.V, At v (val (g * z)) := by
  let R := hO.finite_ram.toFinset
  have hR : ∀ v, v ∈ R ↔ Z.Ram v := fun v ↦ hO.finite_ram.mem_toFinset
  let T := (S.V ∪ (finite_not_Ksub g).toFinset).filter fun v ↦ ¬ Z.Ram v
  obtain ⟨z, hz, h1, h2, h3⟩ := exists_move_abs (X := sys Z) (V := R) (k := k) (N := N)
    (strong hO) (fun a ha b hb ↦ hN a b (fun v hv ↦ mem_deepOn.1 ha v ((hR v).2 hv))
      fun v hv ↦ mem_deepOn.1 hb v ((hR v).2 hv)) T
    (fun v hv ↦ have h := (Finset.mem_filter.1 hv).2; ⟨mt (hR v).1 h, comm_top h⟩)
    (fun v ↦ Z.toLoc v g⁻¹) c
  have hT : ∀ v ∈ T, g * z ∈ FG Z v c := fun v hv ↦ by
    have : (Z.toLoc v g⁻¹)⁻¹ * Z.toLoc v z ∈ Ksub Z v c := h1 v hv
    rwa [← map_inv, inv_inv, ← map_mul] at this
  refine ⟨z, hz, (nr_iff_FG S).2 fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hr : Z.Ram v
    · exact mul_mem (hg v hr) (h2 v ((hR v).2 hr))
    · exact hT v (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hv, hr⟩)
  · by_cases hr : Z.Ram v
    · exact mem_Ksub0_toLoc.1 (FG_anti (Nat.zero_le c) (mul_mem (hg v hr) (h2 v ((hR v).2 hr))))
    by_cases hvT : v ∈ T
    · exact mem_Ksub0_toLoc.1 (FG_anti (Nat.zero_le c) (hT v hvT))
    have : Z.toLoc v g ∈ Ksub Z v 0 := by_contra fun h ↦
      hvT (Finset.mem_filter.2 ⟨Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h), hr⟩)
    exact (mem_Ksub0_toLoc.1 this).mul (mem_Ksub0_toLoc.1 (h3 v (mt (hR v).1 hr) hvT))

/-! ### Assembly -/

theorem exists_md (hO : OrderApi Z) {Δ : ℕ} (hΔ : Δ ≠ 0) :
    ∃ S : Md, (∀ v, Z.Ram v → v ∈ S.V) ∧ ∀ v, Abv Δ v → v ∈ S.V := by
  classical
  obtain ⟨v₀, -⟩ := exists_outside ∅
  refine ⟨⟨insert v₀ (hO.finite_ram.toFinset ∪ abvSet ℚ Δ), Finset.insert_nonempty _ _⟩,
    fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hO.finite_ram.mem_toFinset.2 hv))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ((mem_abvSet hΔ).2 hv))

/-- The main step: deep elements that are integral outside `S.V` lie in the kernel. -/
theorem exists_kill_int (hO : OrderApi Z) [Finite B] {S : Md} {k Δ : ℕ} {T : Finset Place}
    (hF : ∀ g : Z.G, (S.F Z).nr (k + 1) (val g) → g ∈ F) (hV : ∀ v, Z.Ram v → v ∈ S.V)
    (hΔ : ∀ v, Abv Δ v → v ∈ S.V) (hT : ∀ v ∈ T, v ∉ S.V)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsCyclic (K ≃ₐ[ℚ] K)]
    (hodd : Odd (Module.finrank ℚ K)) (hC : CompFacts K Δ T)
    (e : K ⊗[ℚ] Z.D ≃ₐ[K] Mx Z.n K) :
    ∃ c, ∀ g : Z.G, (S.F Z).nr c (val g) → (∀ v ∉ S.V, At v (val g)) → g ∈ kerG χ := by
  classical
  have hN : Kills S k (kerG χ) := fun a b ha hb ↦ cm_mem_kerG χ (hF a ha) (hF b hb)
  obtain ⟨Q, _, H, hH⟩ := exists_hom hO hV hN
  obtain ⟨C⟩ := nonempty_cyc ℚ K
  have htr := transfers S H C e
  have hf0 : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hB0 : Nat.card B ≠ 0 := Nat.card_pos.ne'
  obtain ⟨c₀, hc₀⟩ := exists_deepen_ker (Z := Z) S (mul_ne_zero hB0 hf0) (k + H.k₀)
  refine ⟨c₀ + (H.k₀ + 1), fun g hg hint ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_outside S.V
  refine hN.oracle_int hO hV g hint (insert v₀ T) (Finset.insert_nonempty _ _)
    (fun v hv ↦ (Finset.mem_insert.1 hv).elim (· ▸ hv₀) (hT v)) (c₀ + (H.k₀ + 1))
    fun z hz hz' hint' L _ _ f pb hL hy hsp ↦ ?_
  rw [← mul_mem_cancel_right hz]
  have hgz : (S.F Z).nr _ (val (g * z)) := (S.F Z).nr_mul hg hz'
  rw [← hy] at hgz hint'
  have hd1 : Algebra.norm ℚ pb.gen = 1 := by rw [← nrdQ_emb hL f, hy, nrdQ_val]
  have hd0 : pb.gen ≠ 0 := fun h ↦ by rw [h, Algebra.norm_zero] at hd1; exact zero_ne_one hd1
  refine with_comp ℚ K L fun E _ _ _ _ _ _ _ hE ↦ ?_
  have hf := hC.disj L E pb hE fun v hv ↦ hsp v (Finset.mem_insert_of_mem hv)
  obtain ⟨a, ha⟩ := htr L E hE hf f
  obtain ⟨j, hj⟩ := exists_pre hE hodd S.hm (fun w hw ↦ hC.unr L E hE w fun h ↦
    hw ((abv_under (K := ℚ) w).1 (S.abv.2 (hΔ _ ((abv_under (K := ℚ) w).2 h))))) a
  obtain ⟨s, hs, hs1, hds⟩ := hc₀ L f hL pb.gen hd1 ((S.F Z).nr_mono (Nat.le_add_right _ _) hgz) j
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Algebra.norm_zero] at hs1; exact zero_ne_one hs1

  rw [pow_mul] at hds
  obtain ⟨w, hw, hw'⟩ := hj pb.gen (s ^ Nat.card B) (by rwa [hf]) hd0 (pow_ne_zero _ hs0)
    fun u hu ↦ by
      have h0 : At (u.under (𝓞 ℚ)) (val (g * z)) :=
        hy ▸ hint' _ (mt (fun h ↦ (abv_under (K := ℚ) u).1 (S.abv.2 h)) hu)
      exact vl_eq_one_of_at f hd0 (hy ▸ h0) (hy ▸ h0.inv)
  rw [hf, ← pow_mul] at hw
  have h1 := ha w hw' (by rw [hw, nrdQ_emb hL f, map_mul, map_pow, hd1, hs1]; simp)
  rw [hw] at h1
  -- back in `G`
  let s' : Z.G := mkG (f s) (by rw [nrdQ_emb hL f, hs1])
  have hs' : s' ^ (Nat.card B * Module.finrank ℚ K) ∈ kerG χ :=
    pow_mem_kerG χ (hF s' ((S.F Z).nr_mono (by omega) hs)) (dvd_mul_right _ _)
  have hval : val (g * z * s' ^ (Nat.card B * Module.finrank ℚ K)) =
      f (pb.gen * s ^ (Nat.card B * Module.finrank ℚ K)) := by
    rw [val_mul, val_pow, val_mkG, map_mul, map_pow, hy]
  rw [← mul_mem_cancel_right hs']
  refine hH _ ?_ (hval ▸ h1)
  rw [hval, map_mul, map_pow]
  refine (S.F Z).nr_mul ((S.F Z).nr_mono (Nat.le_add_left _ _) hgz) ?_
  rw [← val_mkG (f s) (by rw [nrdQ_emb hL f, hs1]), ← val_pow, nr_iff_FG]
  exact fun v hv ↦ pow_mem ((nr_iff_FG S).1 ((S.F Z).nr_mono (by omega) hs) v hv) _

/-- Continuity of abelian quotients, given the facts on composita. -/
theorem abelianMP_of (hO : OrderApi Z) {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsCyclic (K ≃ₐ[ℚ] K)] (hodd : Odd (Module.finrank ℚ K)) (e : K ⊗[ℚ] Z.D ≃ₐ[K] Mx Z.n K)
    {Δ : ℕ} (hΔ0 : Δ ≠ 0)
    (hC : ∀ S : Md, ∃ T : Finset Place, (∀ v ∈ T, v ∉ S.V) ∧ CompFacts K Δ T) :
    AbelianMP Z := by
  intro n hn F hF B _ _ χ
  obtain ⟨S, hV, hΔ⟩ := exists_md hO hΔ0
  obtain ⟨T, hT, hC⟩ := hC S
  have hmem : ∀ g : Z.G, (∀ v, Z.Ram v → g ∈ FG Z v n) → g ∈ F := fun g ↦
    mem_of_deep hn hF le_rfl
  obtain ⟨c, hc⟩ := exists_kill_int χ hO (S := S) (k := n)
    (fun g hg ↦ hmem g fun v hv ↦ FG_anti (Nat.le_succ n) ((nr_iff_FG S).1 hg v (hV v hv)))
    hV hΔ hT hodd hC e
  refine ⟨S.m ^ c, pow_ne_zero _ S.hm, fun g hg ↦ ?_⟩
  obtain ⟨z, hz, h1, h2⟩ := exists_normalize hO (S := S) (k := n) (N := kerG χ)
    (fun a b ha hb ↦ cm_mem_kerG χ (hmem a ha) (hmem b hb)) g (c := c) fun v hv ↦ by
      have := nearRam_iff.1 hg v hv
      rwa [ordN_pow S.hm, ordN_modV (hV v hv), mul_one] at this
  exact (mem_kerG χ).1 ((mul_mem_cancel_right hz).1 (hc _ h1 h2))

end
end Inputs.AM
