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

public import FunctionFieldKernel.Orbits.Quat
public import FunctionFieldKernel.Orbits.Local
public import FunctionFieldKernel.Algebra.Comp

/-!
# A base embedding carrying `OInt L` into `O` near a fixed finite set of places
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OrbitCount

open KernelCore

open KernelCore.Algebra Submodule

noncomputable section

variable {K : Type} [Field K] [FFld K] {a b : K}

theorem qemb_qinv (v : FP K) (g : Quat a b) :
    qemb v (qinv g) = qinv (qemb v g) := by
  rw [qinv, qinv, qmap_smul, map_inv₀, nrd_qmap, qmap_star]

theorem comp_mul_right {v : FP K} {I O : GMod a b} (hR : ∀ x ∈ I, ∀ y ∈ O, x * y ∈ I)
    {x y : Dv a b v} (hx : x ∈ comp v I) (hy : y ∈ comp v O) : x * y ∈ comp v I := by
  have key : ∀ z ∈ I, qemb v z * y ∈ comp v I := fun z hz =>
    comp_induction (P := fun y => qemb v z * y ∈ comp v I) hy
      (fun w hw => by rw [← map_mul]; exact mem_comp (hR z hz w hw))
      (by rw [mul_zero]; exact zero_mem _) (fun _ _ h h' => by rw [mul_add]; exact add_mem h h')
      fun c hc _ h => by rw [mul_smul_comm]; exact lsmul hc h
  exact comp_induction (P := fun x => x * y ∈ comp v I) hx key
    (by rw [zero_mul]; exact zero_mem _) (fun _ _ h h' => by rw [add_mul]; exact add_mem h h')
    fun c hc _ h => by rw [smul_mul_assoc]; exact lsmul hc h

/-- A scalar close to `1` on `T` and close to `0` at `v`. -/
theorem exists_cutoff (T : Finset (FP K)) {v : FP K} (hv : v ∉ T) (n : ℕ) :
    ∃ c : OInt K, (∀ w ∈ T, ‖emb w (c : K) - 1‖ ≤ ‖pi w‖ ^ n) ∧ ‖emb v (c : K)‖ ≤ ‖pi v‖ ^ n := by
  classical
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert v T) (·.asIdeal)
    (fun _ => n) (fun w _ => w.prime) (fun _ _ _ _ h h' => h (IsDedekindDomain.HeightOneSpectrum.ext h'))
    fun w => if (w : FP K) = v then 0 else 1
  refine ⟨c, fun w hw => ?_, ?_⟩
  · have := hc w (Finset.mem_insert_of_mem hw)
    rw [ite_eq_right (show w ≠ v from fun e => hv (e ▸ hw)), ← norm_int_le_pi_pow_iff] at this
    simpa using this
  · have := hc v (Finset.mem_insert_self _ _)
    rw [ite_eq_left rfl, sub_zero] at this
    exact norm_int_le_pi_pow_iff.2 this

/-- One global element of `I` generating `I` at every place of `T`. -/
theorem exists_global_gen (hD : Aniso a b) {O I : GMod a b}
    (hmax : ∀ v, Algebra.IsMaxOrder (comp v O)) (hI : IsLat I)
    (hR : ∀ x ∈ I, ∀ y ∈ O, x * y ∈ I) (T : Finset (FP K)) :
    ∃ g ∈ I, ∀ v ∈ T, Gen (comp v O) (comp v I) (qemb v g) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert v T hv ih =>
    obtain ⟨g, hg, hgT⟩ := ih
    obtain ⟨h, hh⟩ := exists_gen (emb_ne_zero v (aniso_a hD)) (emb_ne_zero v (aniso_b hD))
      (hmax v) (hI.isLat_comp v) fun _ hx _ hy => comp_mul_right hR hx hy
    obtain ⟨ε, hε, hnear⟩ := hh.near (hmax v).1
    obtain ⟨g', hg', hclose⟩ := exists_approx hh.1 hε
    have hg'v := hnear _ (mem_comp hg') hclose
    -- a common depth
    have hdepth : ∀ w : FP K, ∀ f ∈ I, Gen (comp w O) (comp w I) (qemb w f) →
        ∃ n : ℕ, ∀ c : OInt K, ‖emb w (c : K)‖ ≤ ‖pi w‖ ^ n → ∀ f' ∈ I,
          Gen (comp w O) (comp w I) (qemb w (f + c • f')) := fun w f hf hgen => by
      obtain ⟨ε, hε, hnear⟩ := hgen.near (hmax w).1
      obtain ⟨C, hC, hC'⟩ := (hI.isLat_comp w).bdd
      obtain ⟨n, hn⟩ := exists_pi_pow_le (v := w) (div_pos hε hC)
      rw [norm_pow] at hn
      refine ⟨n, fun c hc f' hf' => hnear _ (mem_comp (add_mem hf (I.smul_mem c hf'))) ?_⟩
      rw [map_add, add_sub_cancel_left, qemb_smul]
      refine ((hC' _ (mem_comp hf')).smul _).mono ?_
      rw [← le_div_iff₀ hC]; exact hc.trans hn
    choose! n hn using fun w hw => hdepth w g hg (hgT w hw)
    obtain ⟨m, hm⟩ := hdepth v g' hg' hg'v
    obtain ⟨c, hcT, hcv⟩ := exists_cutoff T hv (max m (T.sup n))
    have hmono : ∀ (w : FP K) {k : ℕ}, k ≤ max m (T.sup n) →
        ‖pi w‖ ^ max m (T.sup n) ≤ ‖pi w‖ ^ k := fun w k hk =>
      pow_le_pow_of_le_one (norm_nonneg _) (norm_pi_lt w).le hk
    have hdiff : g' - g ∈ I := sub_mem hg' hg
    refine ⟨g + (1 - c) • (g' - g), add_mem hg (I.smul_mem _ hdiff), fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · have := hm c (hcv.trans (hmono w (le_max_left _ _))) _ (neg_mem hdiff)
      have e : g + (1 - c) • (g' - g) = g' + c • -(g' - g) := by
        rw [sub_smul, one_smul, smul_neg]; abel
      rwa [e]
    · refine hn w hw (1 - c) ?_ _ hdiff
      have := (hcT w hw).trans (hmono w (le_max_of_le_right (Finset.le_sup hw)))
      rw [norm_sub_rev] at this
      simpa using this

variable {L : Type} [Field L] [FFld L] [_root_.Algebra K L] [Ext K L]

set_option linter.style.haveILetI false in
theorem finite_up [FiniteDimensional K L] [_root_.Algebra.IsSeparable K L] :
    Module.Finite (OInt K) (OInt L) := by
  have : IsIntegralClosure (OInt L) (OInt K) L :=
    { algebraMap_injective := OInt.coe_injective
      isIntegral_iff := fun {x} => Ext.compat (K := K) x }
  have : Module.IsTorsionFree (OInt K) L := Module.isTorsionFree_iff_algebraMap_injective.2
    ((algebraMap K L).injective.comp OInt.coe_injective)
  exact IsIntegralClosure.finite (OInt K) K L (OInt L)

theorem coe_smul_up (r : OInt K) (y : OInt L) :
    algebraMap (OInt L) L (r • y) = (r : K) • algebraMap (OInt L) L y := by
  rw [_root_.Algebra.smul_def, map_mul, algebraMap_up, _root_.Algebra.smul_def, ← coe_up]

/-- The right ideal `ψ(OInt L) O`. -/
def extO (ψ : L →ₐ[K] Quat a b) (O : GMod a b) : GMod a b :=
  ⨆ y : OInt L, O.map (mulLin (ψ (y : L)))

theorem extO_le {ψ : L →ₐ[K] Quat a b} {O M : GMod a b}
    (h : ∀ y : OInt L, ∀ o ∈ O, ψ y * o ∈ M) : extO ψ O ≤ M :=
  iSup_le fun i => by rintro _ ⟨o, ho, rfl⟩; exact h _ o ho

theorem mem_extO {ψ : L →ₐ[K] Quat a b} {O : GMod a b} (y : OInt L) {o : Quat a b} (ho : o ∈ O) :
    ψ y * o ∈ extO ψ O :=
  mem_iSup_of_mem (p := fun y : OInt L => O.map (mulLin (ψ (y : L)))) y ⟨o, ho, rfl⟩

theorem le_extO (ψ : L →ₐ[K] Quat a b) (O : GMod a b) : O ≤ extO ψ O := fun o ho => by
  simpa using mem_extO (ψ := ψ) 1 ho

theorem isLat_extO [Module.Finite (OInt K) (OInt L)] (ψ : L →ₐ[K] Quat a b) {O : GMod a b}
    (hO : IsLat O) : IsLat (extO ψ O) := by
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := OInt K) (M := OInt L)
  let N : GMod a b := ⨆ y : S, O.map (mulLin (ψ ((y : OInt L) : L)))
  have hN : extO ψ O = N := by
    refine le_antisymm (extO_le fun y o ho => ?_) (iSup_le fun y => le_iSup_of_le y.1 le_rfl)
    have hy : y ∈ span (OInt K) (S : Set (OInt L)) := hS ▸ mem_top
    induction hy using span_induction with
    | mem y hy => exact mem_iSup_of_mem (p := fun y : S => O.map (mulLin (ψ ((y : OInt L) : L)))) ⟨y, hy⟩ ⟨o, ho, rfl⟩
    | zero => simp
    | add y z _ _ h h' =>
      rw [OInt.coe_eq_algebraMap, map_add, map_add, add_mul]; exact add_mem h h'
    | smul r y _ h =>
      rw [OInt.coe_eq_algebraMap, coe_smul_up, map_smul, smul_mul_assoc, ← gsmul]
      exact N.smul_mem r h
  exact ⟨hN ▸ fg_iSup _ fun _ => hO.fg.map _,
    fun x => let ⟨r, hr, h⟩ := hO.full x; ⟨r, hr, le_extO ψ O h⟩⟩

theorem extO_mul_left {ψ : L →ₐ[K] Quat a b} {O : GMod a b} (z : OInt L) {x : Quat a b}
    (hx : x ∈ extO ψ O) : ψ z * x ∈ extO ψ O :=
  extO_le (M := (extO ψ O).comap (mulLin (ψ z))) (fun y o ho => by
    change ψ z * (ψ y * o) ∈ extO ψ O
    rw [← mul_assoc, ← map_mul, ← map_mul]; exact mem_extO (z * y) ho) hx

theorem extO_mul_right {ψ : L →ₐ[K] Quat a b} {O : GMod a b} (hO : Algebra.IsOrder O)
    {x y : Quat a b} (hx : x ∈ extO ψ O) (hy : y ∈ O) : x * y ∈ extO ψ O :=
  extO_le (M := (extO ψ O).comap (mulLinR y)) (fun z o ho => by
    change ψ z * o * y ∈ extO ψ O
    rw [mul_assoc]; exact mem_extO z (hO.mul_mem ho hy)) hx

/-- A common denominator for a finitely generated module. -/
theorem exists_den_le {O M : GMod a b} (hO : IsLat O) (hM : M.FG) :
    ∃ r : OInt K, r ≠ 0 ∧ ∀ x ∈ M, r • x ∈ O :=
  let ⟨r, hr, h⟩ := hO.exists_smul_le hM
  ⟨r, Algebra.ne_zero_of_map hr, fun x hx => by rw [gsmul]; exact h (smul_mem_scale _ hx)⟩

/-- **Base embedding.** Some conjugate of `ψ` carries `r OInt L` into `O` with `r` prime to `β`. -/
theorem exists_base [Module.Finite (OInt K) (OInt L)] (hD : Aniso a b) {O : GMod a b} (hO : KernelCore.IsOrder O)
    (hmax : ∀ v, Algebra.IsMaxOrder (comp v O)) {β : OInt K} (hβ : β ≠ 0)
    (ψ : L →ₐ[K] Quat a b) :
    ∃ g : (Quat a b)ˣ, ∃ r ∈ adm β, ∀ y : OInt L, r • cj g (ψ y) ∈ O := by
  have hO' := isOrder_iff.1 hO
  have hI := isLat_extO ψ hO'.toIsLat
  obtain ⟨g, hg, hgT⟩ := exists_global_gen hD hmax hI (fun _ hx _ hy => extO_mul_right hO' hx hy)
    (finite_mem hβ).toFinset
  -- make `g` nonzero
  obtain ⟨g, hg, hg0, hgT⟩ : ∃ g ∈ extO ψ O, nrd g ≠ 0 ∧
      ∀ v ∈ (finite_mem hβ).toFinset, Gen (comp v O) (comp v (extO ψ O)) (qemb v g) := by
    by_cases h0 : g = 0
    · refine ⟨1, le_extO ψ O hO.one_mem, by simp, fun v hv => ?_⟩
      exact absurd (by simp [h0]) (hgT v hv).2.1
    · exact ⟨g, hg, isUnit_iff_nrd.1 (isUnit_of_ne hD h0), hgT⟩
  let u := mkUnit g hg0
  let f : OInt L →ₗ[OInt K] Quat a b :=
    ((cjHom ψ u).restrictScalars (OInt K)).toLinearMap ∘ₗ (_root_.Algebra.linearMap (OInt L) L).restrictScalars _
  let M : GMod a b := LinearMap.range f
  have hM : M.FG := by
    rw [show M = (⊤ : Submodule (OInt K) (OInt L)).map f from (Submodule.map_top f).symm]
    exact Module.Finite.fg_top.map f
  obtain ⟨d, hd, hdM⟩ := exists_den_le hO'.toIsLat hM
  let J : Ideal (OInt K) := ⨅ x ∈ M, den O x
  have hJ : ∀ r, r ∈ J ↔ ∀ x ∈ M, r • x ∈ O := fun r => by simp [J, mem_den]
  have hJ0 : J ≠ ⊥ := fun e => hd (by have := (hJ d).2 hdM; rwa [e] at this)
  have hloc : ∀ v ∈ (finite_mem hβ).toFinset, M ≤ locz v O := by
    rintro v hv _ ⟨y, rfl⟩
    change qinv g * ψ y * g ∈ locz v O
    rw [← qemb_mem_comp hO'.toIsLat, mul_assoc, map_mul, qemb_qinv v g]
    exact (hgT v hv).2.2 _ (mem_comp (extO_mul_left y hg))
  obtain ⟨r, hr, hsupp⟩ := exists_supp (W := {v | β ∉ v.asIdeal}) hJ0 fun v hv hle => by
    obtain ⟨S, hS⟩ := hM
    have h1 : ∀ x ∈ S, x ∈ locz v O := fun x hx =>
      hloc v ((Set.Finite.mem_toFinset _).2 (not_not.1 hv)) (hS ▸ subset_span hx)
    choose! t ht htx using fun x hx => mem_locz.1 (h1 x hx)
    have hprod : ∏ x ∈ S, t x ∈ v.asIdeal.primeCompl := prod_mem fun x hx => ht x hx
    refine hprod (hle ((hJ _).2 fun x hx => ?_))
    have : M ≤ O.comap (LinearMap.lsmul (OInt K) _ (∏ x ∈ S, t x)) := by
      rw [← hS, span_le]
      intro x hx
      obtain ⟨t', ht'⟩ := Finset.dvd_prod_of_mem t hx
      change (∏ x ∈ S, t x) • x ∈ O
      rw [ht', mul_comm, mul_smul]; exact O.smul_mem _ (htx x hx)
    exact this hx
  refine ⟨u, r, ⟨hsupp.1, ?_⟩, fun y => (hJ r).1 hr _ ⟨y, rfl⟩⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  let v : FP K := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP
    (OInt.not_isField K)⟩
  exact hsupp.2 v (hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self r)))
    (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self β)))

end

end OrbitCount
