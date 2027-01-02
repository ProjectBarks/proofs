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

public import ThinPart.GapTheory.CoreSeed

@[expose] public section

set_option linter.all false

/-!
# A controlled modulus for the canonical Lie lattice

Given a strongly regular element `γ` of `Γ` moving a point `x` by at most `R`, where `x` is
also moved by at most `R` by a rich family, there are a nonzero modulus `a` off which
`lieLat r` is self-dual and `𝓞 k [Γ]` is its endomorphism ring, and `D` vectors of `lieLat r`
with nonzero Killing discriminant `b`, both of logarithmic norm at most `C (R + d)`.
-/

set_option autoImplicit false
set_option linter.all false

namespace GapTheory.Lat

open Matrix Finset ThinPart Shared NumberField Real
open LieArith (repLat mem_repLat TorOf regTest nrP pl0 lrep)
open OrbitGeom (displ trProf famSet displ_mul2)

noncomputable section

/-- A spanning family contains `D` vectors of nonzero Killing discriminant. -/
theorem exists_kgram_ne {D : ℕ} {K ι : Type} [Field K] {c : Bracket D K}
    (hc : IsSemisimple c) (v : ι → Vec D K) (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ f : Fin D → ι, (kgram c (v ∘ f)).det ≠ 0 := by
  let B := (Module.Basis.ofSpan hv.ge).reindex
    ((Module.Basis.ofSpan hv.ge).indexEquiv (Pi.basisFun K (Fin D)))
  have hB : ∀ i, ∃ j, v j = B i := fun i =>
    Module.Basis.ofSpan_subset hv.ge ⟨_, (Module.Basis.reindex_apply _ _ i).symm⟩
  choose f hf using hB
  have e : v ∘ f = B := funext hf
  refine ⟨f, ?_⟩
  rw [e]
  intro h0
  obtain ⟨d, hd, hG⟩ := exists_mulVec_eq_zero_iff.2 h0
  have hG' : ∀ i, killing c (B i) (∑ j, d j • B j) = 0 := fun i =>
    (congrFun (gm_comb B (kφ c B) d) i).trans (congrFun hG i)
  have h1 : LevelTheory.Ad.kilL c (∑ j, d j • B j) = 0 :=
    B.ext fun i => (LevelTheory.Ad.kil_comm _ _ _).trans (hG' i)
  exact hd (funext (Fintype.linearIndependent_iff.1 B.linearIndependent d
    (LieArith.eq_zero_of_killing hc fun y => LinearMap.congr_fun h1 y)))

theorem span_orbit {D : ℕ} {K : Type} [Field K] {b : Fin D × Fin D → Mat D K}
    (hb : OrbitGeom.disc b ≠ 0) {x₀ : Vec D K} (hx : x₀ ≠ 0) :
    Submodule.span K (Set.range fun i => b i *ᵥ x₀) = ⊤ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  refine eq_top_iff.2 fun u _ => ?_
  have hc : OrbitGeom.disc b * (LinearMap.proj k : Vec D K →ₗ[K] K) x₀ ≠ 0 := mul_ne_zero hb hk
  rw [← Submodule.smul_mem_iff _ hc, OrbitGeom.rankOne_eq hb]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The logarithm of the absolute norm. -/
def logN {k : Type} [Field k] [NumberField k] (a : 𝓞 k) : ℝ := log (Algebra.norm ℤ a).natAbs

theorem logN_eq {k : Type} [Field k] [NumberField k] (a : 𝓞 k) :
    logN a = log ‖∏ σ : k →+* ℂ, σ (a : k)‖ := by
  rw [← LieArith.nm_eq_prod_emb, LieArith.nm, Ideal.absNorm_span_singleton, logN]

variable {A : Amb} {P : Arith A}

/-- A modulus `a` off which `lieLat r` is self-dual and the order is its endomorphism ring,
and `D` vectors of `lieLat r` with Killing discriminant `b`, both of size at most `E`. -/
def HasMod (r : Rat P) (E : ℝ) : Prop :=
  ∃ (a b : 𝓞 P.k) (z : Fin P.D → Vec P.D P.k), a ≠ 0 ∧ b ≠ 0 ∧
    log (Algebra.norm ℤ a).natAbs ≤ E ∧ log (Algebra.norm ℤ b).natAbs ≤ E ∧
    (∀ i, z i ∈ lieLat r) ∧ (Matrix.of fun i j => killing P.ck (z i) (z j)).det = b ∧
    ∀ v : Plc P.k, a ∉ v.asIdeal → SelfDualAt (lieLat r) v P.ck ∧ r.EndAt (lieLat r) v

theorem HasMod.mono {r : Rat P} {E E' : ℝ} (h : HasMod r E) (hE : E ≤ E') : HasMod r E' :=
  let ⟨a, b, z, h1, h2, h3, h4, h5⟩ := h; ⟨a, b, z, h1, h2, h3.trans hE, h4.trans hE, h5⟩

/-- The exponent of the Killing pairings. -/
def kilE (n B : ℕ) : ℕ := seedE n B + seedE n B + (2 * n + 5) + n + n

/-- The exponent of the modulus. -/
def modE (n B : ℕ) : ℕ := n * n * (3 + n * n) + n * (kilE n B + n)

theorem logN_le {R : ℝ} (hR : 0 ≤ R) {e : ℕ} {a : 𝓞 P.k} (ha : a ≠ 0)
    (h : Bd id (un P R) e (a : P.k)) : logN a ≤ e * (A.n + 1) * (R + P.deg) := by
  have ha' : (a : P.k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha
  rw [logN_eq]
  refine (OrbitGeom.sum_negLog_le a.2 ha' (fun σ => e * un P R σ) (fun σ => ?_)
    fun σ => (log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero σ).2 ha'))).2 (h.2 σ)).1.trans ?_
  · have := one_le_un (P := P) hR σ; positivity
  rw [← mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [un]
  rw [sum_add_distrib, sum_const, card_univ, Embeddings.card, nsmul_eq_mul, mul_one]
  have h1 : ∑ σ, trProf P.pr R σ ≤ A.n * P.deg + A.n * R := OrbitGeom.sum_trProf_le
    (GapTheory.multFree P) hR
  change _ + P.deg ≤ _
  linarith

theorem displ_inv' {g : P.Γ} {x : A.G} : displ ((g⁻¹ : P.Γ) : A.G) x = displ (g : A.G) x := by
  unfold displ
  rw [← (OrbitGeom.opLen A.c).len_inv]; congr 1; push_cast; group

/-- The displacement of `δ γ^i δ⁻¹`. -/
theorem displ_conj_pow {δ γ : P.Γ} {x : A.G} {R : ℝ} (hδ : displ (δ : A.G) x ≤ R)
    (hγ : displ (γ : A.G) x ≤ R) (i : ℕ) :
    displ ((δ * γ ^ i * δ⁻¹ : P.Γ) : A.G) x ≤ R + i * R + R :=
  displ_mul2 (displ_mul2 hδ (LieArith.displ_pow_le hγ i)) (displ_inv'.trans_le hδ)

theorem orbit_mem {r : Rat P} {x₀ : Vec P.D P.k} (h : x₀ ∈ lieLat r) {M : Mat P.D P.k}
    (hM : M ∈ repLat r.σ) : M *ᵥ x₀ ∈ lieLat r := by
  induction hM using Submodule.span_induction with
  | mem M hM => obtain ⟨γ, rfl⟩ := hM; exact rat_mem_lieLat γ h
  | zero => simp
  | add M N _ _ hM hN => rw [add_mulVec]; exact add_mem hM hN
  | smul s M _ hM => rw [smul_mulVec]; exact Submodule.smul_mem _ _ hM

theorem hasMod_of_tor {N B : ℕ} (hN : 0 < N) (hU : LevelTheory.Loc.Unif A.n N B) {r : Rat P}
    {γ : P.Γ} (G : TorOf r γ) {R : ℝ} (hR : 0 ≤ R) {x : A.G} (hx : displ (γ : A.G) x ≤ R)
    (hs : r.Seen R x) : HasMod r (modE A.n B * (A.n + 1) * (R + P.deg)) := by
  obtain ⟨Q⟩ := OrbitGeom.nonempty_compl P.simple P.proj
  obtain ⟨x₀, m, d, h0, hm, hd, e⟩ := exists_seed hN hU Q G hR hx
  obtain ⟨_, t, ht, htx⟩ := hs
  have hu := one_le_un (P := P) hR
  have hD := GapTheory.dim_le_n P
  have : Nonempty (Fin P.D) := ⟨⟨0, P.simple.1⟩⟩
  have hx₀ : x₀ ∈ lieLat r := by
    rw [mem_lieLat, e]; exact sum_smul_mem _ (fun i => (hd i).1) fun i => mem_repLat _ _
  let w : Fam P.D P.Γ := fun i => t (.inl i)
  have hw : ∀ i, displ (w i : A.G) x ≤ R := fun i => htx _
  have hb : ∀ i, OrbitGeom.baseMat r.σ t i ∈ repLat r.σ := fun i => mem_repLat _ _
  obtain ⟨f, hf⟩ := exists_kgram_ne P.simple.2.1 _ (span_orbit ht.1 h0)
  let z : Fin P.D → Vec P.D P.k := fun i => r.σ (w (f i)) *ᵥ x₀
  have hz : ∀ i, z i ∈ lieLat r := fun i => rat_mem_lieLat _ hx₀
  have had : ∀ i, ad P.ck (z i) = ∑ l : Fin m, d l • r.σ (w (f i) * γ ^ (l : ℕ) * (w (f i))⁻¹) :=
    fun i => by
      simp only [z, ad_rat, e, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, map_mul]
  have hm' : Fintype.card (Fin m) ≤ A.n := by simpa using hm
  have hk : ∀ i j, Bd id (un P R) (kilE A.n B) (kgram P.ck z i j) := fun i j => by
    change Bd _ _ _ (ad P.ck (z i) * ad P.ck (z j)).trace
    rw [had, had, sum_mul, trace_sum]
    refine Bd.sum hu hm' fun l => ?_
    rw [mul_sum, trace_sum]
    refine Bd.sum hu hm' fun l' => ?_
    rw [smul_mul_smul_comm, trace_smul, smul_eq_mul, ← map_mul]
    refine ((hd l).mul (hd l')).mul (bd_tr Q r hR (j := 2 * A.n + 4) le_rfl
      ((displ_mul2 (displ_conj_pow (hw _) hx l) (displ_conj_pow (hw _) hx l')).trans ?_))
    have h1 : (l : ℝ) + l' ≤ 2 * A.n := by
      exact_mod_cast (by have := l.2; have := l'.2; omega : (l : ℕ) + l' ≤ 2 * A.n)
    have := mul_le_mul_of_nonneg_right h1 hR
    push_cast; linarith
  have hβ : Bd id (un P R) (A.n * (kilE A.n B + A.n)) (kgram P.ck z).det :=
    Bd.det hu (by simpa using hD) hk
  have hδ : Bd id (un P R) (A.n * A.n * (3 + A.n * A.n))
      (gm (OrbitGeom.baseMat r.σ t) (tφ (OrbitGeom.baseMat r.σ t))).det := by
    refine Bd.det hu (by simpa using Nat.mul_le_mul hD hD) fun i j => ?_
    change Bd _ _ _ (r.σ (w i) * r.σ (w j)).trace
    rw [← map_mul]
    exact bd_tr Q r hR (j := 2) le_rfl ((displ_mul2 (hw i) (hw j)).trans_eq (by push_cast; ring))
  let β : 𝓞 P.k := ⟨_, hβ.1⟩
  let δ : 𝓞 P.k := ⟨_, hδ.1⟩
  have hβ0 : β ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 hf
  have hδ0 : δ ≠ 0 := RingOfIntegers.coe_ne_zero_iff.1 ht.1
  have ha0 : δ * β ≠ 0 := mul_ne_zero hδ0 hβ0
  exact ⟨δ * β, β, z, ha0, hβ0, logN_le hR ha0 (hδ.mul hβ),
    logN_le hR hβ0 (hβ.mono hu (Nat.le_add_left _ _)), hz, rfl, fun v hv =>
      ⟨selfDualAt_lieLat hz hβ0 rfl fun h => hv (v.asIdeal.mul_mem_left _ h),
        endAt_lieLat hz hβ0 rfl hb hδ0 rfl (fun _ => orbit_mem hx₀) (fun i => ⟨_, hb (f i), rfl⟩) hv⟩⟩

/-- **Modulus from a strongly regular element.** -/
theorem exists_hasMod (A : Amb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (r : Rat P) (γ : P.Γ)
    (R : ℝ) (x : A.G), 0 ≤ R → Nonempty (TorOf r γ) → A.disp γ x ≤ R → r.Seen R x →
      HasMod r (C * (R + P.deg)) :=
  let ⟨_, B, hN, hU⟩ := LevelTheory.Loc.exists_unif A.n
  ⟨modE A.n B * (A.n + 1), by positivity, fun _ _ _ _ _ hR ⟨G⟩ hx hs =>
    hasMod_of_tor hN hU G hR hx hs⟩

/-- The same for an element passing the regularity test. -/
theorem exists_hasMod_of_regTest (A : Amb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Arith A) (r : Rat P)
    (γ : P.Γ) (R : ℝ) (x : A.G), 0 ≤ R → regTest P.ck (nrP P) (r.σ γ) ≠ 0 → A.disp γ x ≤ R →
      r.Seen R x → HasMod r (C * (R + P.deg)) :=
  let ⟨C, hC, h⟩ := exists_hasMod A
  ⟨C, hC, fun P r γ R x hR ht => h P r γ R x hR ⟨(LieArith.regTest_rat r γ ht).choose⟩⟩

/-- A probe supplying one short strongly regular element. -/
def regProbe (A : Amb) : ProbeR A fun _ => True where
  q := LieArith.regDeg A.n
  M := 1
  len := lenR A (LieArith.regDeg A.n)
  len_nonneg := Nat.cast_nonneg _
  ok {P} r s := regTest P.ck (nrP P) (r.σ (s 0)) ≠ 0
  avail {P} r _ R x hR hx := by
    have hm : LieArith.regDeg (nrP P) ≤ LieArith.regDeg A.n := by
      have : nrP P ≤ A.n := (Nat.sub_le _ _).trans (GapTheory.dim_le_n P)
      unfold LieArith.regDeg; gcongr
    obtain ⟨γ, h1, h2⟩ := LieArith.exists_of_pf r hR hx
      (LieArith.pf.mono hm (LieArith.pf_regTest (LieArith.pfm_lrep _) _ _))
      (LieArith.exists_regTest P)
    rw [LieArith.regTest_lrep] at h2
    refine ⟨fun _ => γ, (map_ne_zero _).1 h2, fun _ => h1.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith [P.one_le_deg]) (Nat.cast_nonneg _)

/-- A probe whose tuples give a controlled modulus for `lieLat r`. -/
theorem coreLat (A : Amb) : ∃ (T : ProbeR A fun _ => True) (C : ℝ), 0 ≤ C ∧
    ∀ (P : Arith A) (r : Rat P) (s : Fin T.M → P.Γ) (R : ℝ), 0 ≤ R → T.ok r s →
      (∃ x ∈ famSet s R, r.Seen R x) → HasMod r (C * (R + P.deg)) :=
  let ⟨C, hC, h⟩ := exists_hasMod_of_regTest A
  ⟨regProbe A, C, hC, fun P r s R hR hs ⟨x, hx, hseen⟩ =>
    h P r (s (0 : Fin 1)) R x hR hs (hx _) hseen⟩

end

end GapTheory.Lat
