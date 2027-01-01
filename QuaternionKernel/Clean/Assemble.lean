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

public import QuaternionKernel.Clean.Sift

/-!
# Proposition 10 for ideals of a number field
-/

@[expose] public section

namespace QuaternionKernel.Clean

open Finset Real Filter
open scoped Finset
set_option linter.style.openClassical false
open scoped Classical

noncomputable section

open NumberField Ideal IsDedekindDomain
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

/-- Lemma 9(b) in explicit form. -/
def SumB (K : Type) [Field K] [NumberField K] (C : ℝ) (κ : ℕ) : Prop :=
  ∀ v w y Y : ℕ, 5 ≤ v → v ≤ w → w ≤ y → y ≤ Y → ∀ F : Finset (Ideal (𝓞 K)),
    (∀ n ∈ F, RoughIdl w n ∧ y ≤ absNorm n ∧ absNorm n < Y) →
    recSum F ≤ (log ((Y : ℝ) / y) + 1) *
      (C / log v + C * (v : ℝ) ^ κ * (y : ℝ) ^ (-(1 / (Module.finrank ℚ K : ℝ))))

/-- Lemma 9(c) in explicit form, for ideals prime to `M`. -/
def SumC {G : Type} (M : Ideal (𝓞 K)) (det : Ideal (𝓞 K) → G) (C : ℝ) (κ : ℕ) (θ E : ℝ) :
    Prop :=
  ∀ v w Y : ℕ, 5 ≤ v → v ≤ w → w ≤ Y → ∀ (x : G) (F : Finset (Ideal (𝓞 K))),
    (∀ n ∈ F, RoughIdl w n ∧ Disj n M ∧ n ≠ 1 ∧ det n = x ∧ absNorm n < Y) →
    recSum F ≤ (log ((Y : ℝ) / w) + 1) *
      (C * θ / log v + E * (v : ℝ) ^ κ * (w : ℝ) ^ (-(1 / (Module.finrank ℚ K : ℝ))))

lemma win_mono {v y Y κ κ' : ℕ} {a a' R R' : ℝ} (hv : 5 ≤ v) (hy : 1 ≤ y) (hyY : y ≤ Y)
    (hκ : κ ≤ κ') (ha : a ≤ a') (hR : 0 ≤ R) (hRR : R ≤ R') :
    (log ((Y : ℝ) / y) + 1) * (a / log v + R * (v : ℝ) ^ κ * iroot (Module.finrank ℚ K) y) ≤
      (log ((Y : ℝ) / y) + 1) *
        (a' / log v + R' * (v : ℝ) ^ κ' * iroot (Module.finrank ℚ K) y) := by
  have hl := one_le_log hv
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : 0 ≤ log ((Y : ℝ) / y) := log_nonneg ((one_le_div hy0).2 (by exact_mod_cast hyY))
  have h2 := iroot_nonneg (Module.finrank ℚ K) hy0.le
  have h3 : 0 ≤ R' := hR.trans hRR
  gcongr

lemma sums_of {C : Consts} {Ca Cb : ℝ} {κ : ℕ} (hd : C.d = Module.finrank ℚ K) (he : 1 ≤ C.e)
    (hκ : κ ≤ C.κ) (hCa : Ca ≤ C.C) (hCb0 : 0 ≤ Cb) (hCb : Cb ≤ C.C)
    (ha : ∀ w Y : ℕ, 5 ≤ w → w ≤ Y → ∀ F : Finset (Ideal (𝓞 K)),
      (∀ n ∈ F, RoughIdl w n ∧ absNorm n ≤ Y) → recSum F ≤ Ca * log Y / log w)
    (hb : SumB K Cb κ) : Sums C (arith K) := by
  refine ⟨fun w Y F hw hwY hF => ?_, fun v w y Y F hv hvw hwy hyY hF => ?_⟩
  · rw [← rsum_unb]
    refine (ha w Y hw hwY _ fun n hn => ?_).trans ?_
    · obtain ⟨a, ha, rfl⟩ := mem_unb.1 hn
      exact ⟨rough_iff.1 (hF a ha).1, (hF a ha).2.le⟩
    · have hl := one_le_log hw
      have h1 : 1 ≤ log Y / log w :=
        (one_le_div (by linarith)).2 (log_le_log (by positivity) (by exact_mod_cast hwY))
      have := C.C_pos
      rw [mul_div_assoc]
      exact mul_le_mul hCa (le_self_pow₀ h1 (by omega)) (by linarith) this.le
  · rw [← rsum_unb, hd]
    refine (hb v w y Y hv hvw hwy hyY _ fun n hn => ?_).trans
      (win_mono hv (by omega) hyY hκ hCb hCb0 hCb)
    obtain ⟨a, ha, rfl⟩ := mem_unb.1 hn
    exact ⟨rough_iff.1 (hF a ha).1, (hF a ha).2⟩

lemma clsSums_of {G : Type} [AddCommGroup G] {C : Consts} {Cb θ θ' E : ℝ} {κ : ℕ}
    {M : Ideal (𝓞 K)} {D : Det (Idl K) G} {det : Ideal (𝓞 K) → G}
    (hd : C.d = Module.finrank ℚ K) (hκ : κ ≤ C.κ) (hCb : Cb ≤ C.C) (hθ0 : 0 ≤ θ')
    (hθ : θ' ≤ θ) (hE : 0 ≤ E) (hD : ∀ a, D.ok a → Disj a M) (hcls : ∀ a, D.cls a = det a)
    (hc : SumC M det Cb κ θ' E) : ClsSums C (arith K) D θ E := by
  intro v w Y x F hv hvw hwY hF
  rw [← rsum_unb, hd]
  refine (hc v w Y hv hvw hwY x _ fun n hn => ?_).trans
    (win_mono hv (by omega) hwY hκ (mul_le_mul hCb hθ hθ0 C.C_pos.le) hE le_rfl)
  obtain ⟨a, ha, rfl⟩ := mem_unb.1 hn
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF a ha
  exact ⟨rough_iff.1 h1, hD a h2, Idl.coe_ne_one h3, hcls a ▸ h4, h5⟩

/-- A detector on the ideals prime to `M`. -/
structure Detector (M : Ideal (𝓞 K)) where
  G : Type
  [grp : AddCommGroup G]
  det : Ideal (𝓞 K) → G
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → Disj a M → Disj b M → det (a * b) = det a + det b
  two : ∀ x : G, x + x = 0

attribute [instance] Detector.grp

def Detector.toDet {M : Ideal (𝓞 K)} (D : Detector M) : Det (Idl K) D.G :=
  mkDet M D.det D.mul D.two

/-- Cleanness for ideals. -/
def CleanIdl {G : Type} [Zero G] (det : Ideal (𝓞 K) → G) (z h : Ideal (𝓞 K)) : Prop :=
  ∀ e, e ∣ z * h → det e = 0 → e = 1 ∨ e = z ∨ e = h ∨ e = z * h

lemma cleanIdl_of {M : Ideal (𝓞 K)} {D : Detector M} {z h : Idl K}
    (hc : IsClean D.toDet.cls z h) : CleanIdl D.det z h := fun e he h0 => by
  have hne : (z : Ideal (𝓞 K)) * h ≠ 0 := mul_ne_zero (Idl.ne z) (Idl.ne h)
  rcases hc (Idl.mk e (ne_zero_of_dvd_ne_zero hne he)) (Idl.dvd_iff.2 he) h0 with h | h | h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (Or.inl (congrArg Subtype.val h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))

/-- Hypotheses of Proposition 10 on one instance. -/
structure Inst.Good {β : Type} (Rg : Regions K β) (I : Inst K β) (D : Detector I.M) (η : ℝ) :
    Prop extends I.Hyp Rg where
  z_le : ∀ z ∈ I.Ξ Rg, (absNorm (I.out z) : ℝ) ≤ Rg.size I.B I.M ^ (1 + η)
  h_le : ∀ z ∈ I.Ξ Rg, (absNorm (I.out (I.h z)) : ℝ) ≤ Rg.size I.B I.M ^ (1 + η)
  det_h : ∀ z ∈ I.Ξ Rg, D.det (I.out (I.h z)) = 0
  det_F : ∀ z ∈ I.Ξ Rg, D.det (I.out z * I.out (I.h z)) = 0

lemma Inst.Good.hyp {β : Type} {Rg : Regions K β} {I : Inst K β} {D : Detector I.M} {η : ℝ}
    (H : I.Good Rg D η) {B : ℕ}
    (hB : ∀ n : ℕ, (n : ℝ) ≤ Rg.size I.B I.M ^ (1 + η) → n ≤ B) :
    (I.fam Rg).Hyp (arith K) D.toDet B := by
  have H' := H.toHyp
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz p hp h1 h2 => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [arith_N, H'.fz hz]; exact hB _ (H.z_le z hz)
  · rw [arith_N, H'.fh hz]; exact hB _ (H.h_le z hz)
  · change Disj _ _; rw [H'.fz hz]; exact (H'.part_z z hz).2.1
  · change Disj _ _; rw [H'.fh hz]; exact (H'.part_h z hz).2.1
  · rw [Idl.dvd_iff, H'.fz hz] at h1
    rw [Idl.dvd_iff, H'.fh hz] at h2
    exact H'.cop hz p hp h1 h2
  · change D.det _ = 0
    rw [H'.fz hz]
    have := H.det_F z hz
    rwa [D.mul _ _ (H'.part_z z hz).1 (H'.part_h z hz).1 (H'.part_z z hz).2.1
      (H'.part_h z hz).2.1, H.det_h z hz, add_zero] at this
  · change D.det _ = 0
    rw [H'.fh hz]; exact H.det_h z hz

lemma c_le_one {cm : ℝ} (hm : Mertens K cm) : cm ≤ 1 := by
  have h5 := one_le_log (le_refl 5)
  have := hm.2 (5 : ℕ) (5 : ℕ) (by simp) le_rfl ∅ (fun _ => 0) (by simp) (by simp)
  rwa [div_self (by linarith), one_pow, mul_one, prod_empty] at this

/-- **Proposition 10** for ideals of a number field, given Lemma 9 in explicit form. -/
theorem clean_ideals {β : Type} (Rg : Regions K β) {Cb cm : ℝ} {κ κ' : ℕ} (hκ1 : 1 ≤ κ)
    (hκ : Rg.Sieve κ) (hm : Mertens K cm) (hCb : 0 < Cb) (ha : SumRough K Cb)
    (hb : SumB K Cb κ') :
    ∃ θ c₉ η : ℝ, 0 < θ ∧ 0 < c₉ ∧ 0 < η ∧
      ∀ (M : Ideal (𝓞 K)) (D : Detector M) (θ' E : ℝ), 0 ≤ θ' → θ' ≤ θ → 0 ≤ E →
        SumC M D.det Cb κ' θ' E →
      ∃ X₀ : ℝ, ∀ (out : 𝓞 K → Ideal (𝓞 K)) (A c z₀ : 𝓞 K) (B : β), X₀ ≤ Rg.size B M →
        Inst.Good Rg ⟨M, out, A, c, z₀, B⟩ D η →
        ∃ U ⊆ Rg.pts B M z₀,
          c₉ * Rg.size B M / log (Rg.size B M) ^ (2 * Module.finrank ℚ K) ≤ #U ∧
          ∀ z ∈ U, Squarefree (out z * out (A + c ^ 2 * z)) ∧
            CleanIdl D.det (out z) (out (A + c ^ 2 * z)) := by
  have hC0 := Rg.C_nonneg
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  let C : Consts := ⟨Module.finrank ℚ K, hd, max κ κ', le_max_of_le_left hκ1,
    2 * Module.finrank ℚ K, cm, hm.1, Cb, hCb,
    2 * (Rg.C + 1), by positivity⟩
  have S : Sums C (arith K) := sums_of rfl (by change 1 ≤ 2 * _; omega) (le_max_right _ _)
    le_rfl hCb.le le_rfl ha hb
  obtain ⟨θ, c₉, η, hθ, hc₉, hη, hE⟩ := engine C (c_le_one hm) S
  refine ⟨θ, c₉, η, hθ, hc₉, hη, fun M D θ' E hθ0 hθ' hE0 hc => ?_⟩
  obtain ⟨X₀, hX₀⟩ := hE D.toDet E (disj_one M) hE0
    (clsSums_of rfl (le_max_right _ _) le_rfl hθ0 hθ' hE0 (fun _ h => h)
      (fun _ => rfl) hc)
  refine ⟨X₀, fun out A c z₀ B hX H => ?_⟩
  let I : Inst K β := ⟨M, out, A, c, z₀, B⟩
  refine ⟨(I.fam Rg).good (arith K) D.toDet, fun z hz => (Family.mem_good.1 hz).1,
    hX₀ (I.fam Rg) _ hX (fun B hB => H.hyp hB)
      (H.toHyp.sifted hκ rfl rfl hm le_rfl (le_max_left _ _) fun _ h => h), fun z hz => ?_⟩
  obtain ⟨hz, hs, hcl⟩ := Family.mem_good.1 hz
  have h1 := squarefree_of_sqf hs
  have h2 := cleanIdl_of hcl
  rw [Submonoid.coe_mul, H.toHyp.fz hz, H.toHyp.fh hz] at h1
  rw [H.toHyp.fz hz, H.toHyp.fh hz] at h2
  exact ⟨h1, h2⟩

end

end QuaternionKernel.Clean
