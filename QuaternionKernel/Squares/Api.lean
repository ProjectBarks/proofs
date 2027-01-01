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

public import QuaternionKernel.Squares.Member
public import QuaternionKernel.Iface.Local

/-!
# The fixed data and its API in the shared vocabulary
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Classical

namespace QuaternionKernel.Squares

open IsDedekindDomain NumberField Ideal

variable {Z : QuaternionKernel.Setup}

/-- Construction of the fixed data. -/
theorem exists_fixed (hZ : Z.Reduced Z.S) (hR : FiniteRam Z.toAlg) (hm : ManyNonsq Z.k)
    (δ : Defect Z) : ∃ B : Fixed Z, B.δ = δ := by
  obtain ⟨P, hP, hstar⟩ := exists_star Z.S hm
  obtain ⟨G, -, hG⟩ := exists_genCl (∅ : Finset (Pl Z.k))
  have h6 : (6 : 𝓞 Z.k) ≠ 0 := by norm_num
  have hR' : {v : Pl Z.k | Z.Ram v}.Finite := hR
  set q₀ : Finset (Pl Z.k) := δ.E ∪ hR'.toFinset ∪ P
  have hq : ∀ q ∈ q₀, q ∉ Z.S := fun q hq => by
    simp only [q₀, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    exacts [(δ.E_spec q hq).1, fun h => hZ.1 q h hq, hP q hq]
  set T : Finset (Pl Z.k) := Z.S ∪ q₀ ∪ (finite_mem h6).toFinset ∪ G
  have hT : GenCl T := hG.mono Finset.subset_union_right
  obtain ⟨r, g, hg, hcov⟩ := exists_basis hT
  refine ⟨⟨δ, T, q₀, fun v hv => by simp [T, hv], fun q h => ⟨by simp [T, h], hq q h⟩,
    fun q h => by simp [q₀, h], fun q h => by simp [q₀, h], fun q h => by simp [T, h],
    hstar.imp_right fun ⟨q, h, h'⟩ => ⟨q, by simp [q₀, h], h'⟩, fun e he => ?_, r, g,
    fun i => supp_iff.2 (hg i), hcov⟩, rfl⟩
  obtain ⟨s, b, hs, -, hsT, e'⟩ := hT e he
  exact ⟨s, suppOn_iff.2 ⟨hs, hsT⟩, b, e'⟩

variable (B : Fixed Z) {Qv : Finset (Pl Z.k)} {m : ℕ}

theorem genCl : GenCl B.T₀ := fun I hI => by
  obtain ⟨r, hr, b, e⟩ := B.partner I hI
  obtain ⟨hr0, hrT⟩ := suppOn_iff.1 hr
  exact ⟨r, b, hr0, by rintro rfl; exact mul_ne_zero hI hr0 (by simpa using e), hrT, e⟩

theorem setting (hQ : B.AdmSet m Qv) : Setting B.T₀ Qv :=
  ⟨genCl B, fun q hq => odd_of_six fun h => hq (B.small q h), fun v hv => (hQ.2.1 v hv).1⟩

theorem cls_eq {b : 𝓞 Z.k} (hb : b ≠ 0) : B.cls b = out B.T₀ b := outIdl_eq _ hb

theorem inD₀_iff {e : Ideal (𝓞 Z.k)} (he : e ≠ 0) :
    B.InD₀ Qv e ↔ ∃ b, Rep B.T₀ e b ∧ ∀ v ∈ Qv, SqAt v b := by
  simp only [Fixed.InD₀, Rep, expo_eq _ he, sqAt_iff]
  exact exists_congr fun _ => ⟨fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨a, b, c⟩⟩

theorem suppA {A c : 𝓞 Z.k} (hp : FamParams Z A c) : A ≠ 0 ∧ ∀ v ∉ Z.S, A ∉ v.asIdeal :=
  supp_iff.1 hp.1

theorem adm_excl {e : Ideal (𝓞 Z.k)} : PrimeTo (B.T₀ ∪ Qv) e ↔ Adm' B.T₀ Qv e :=
  primeTo_iff.trans adm_iff.symm

theorem unitMod_iff {a : 𝓞 Z.k} : UnitMod (prodV Qv) a ↔ ∀ v ∈ Qv, a ∉ v.asIdeal :=
  forall_congr' fun _ => imp_congr_left prodV_le

/-- The detector attached to an admissible set. -/
noncomputable def detector (hQ : B.AdmSet m Qv) : B.Det Qv where
  excl := B.T₀ ∪ Qv
  mem_excl _ := Finset.mem_union
  D :=
    { G := Grp B.T₀ Qv
      two := grp_add_self
      V := prodV Qv
      V_supp := ⟨by rw [prodV_eq]; exact rad_ne _, fun v hv =>
        Finset.mem_union_right _ (prodV_le.1 hv)⟩
      det := Det B.T₀ Qv
      det_mul := fun _ _ ha hb => (setting B hQ).Det_mul ((adm_excl B).1 ha) ((adm_excl B).1 hb)
      chi := fun a => cls B.T₀ Qv (up a)
      chi_mul := fun _ _ ha hb => (setting B hQ).cls_mul' (unitMod_iff.1 ha) (unitMod_iff.1 hb)
      chi_congr := fun _ _ ha h => (setting B hQ).cls_congr_mod (unitMod_iff.1 ha) fun _ hv =>
        prodV_le.2 hv h
      chi_surj := fun x => by
        obtain ⟨a, ha, e⟩ := (setting B hQ).cls_surj x
        exact ⟨a, unitMod_iff.2 ha, e⟩
      det_span := fun _ h => (setting B hQ).Det_span ((adm_excl B).1 h) }
  V_eq := rfl
  card := (setting B hQ).card_grp' B.basis (fun i => supp_iff.1 (B.basis_supp i)) B.basis_span
  det_zero e he := ((setting B hQ).Det_zero_iff ((adm_excl B).1 he)).trans (inD₀_iff B he.1).symm
  det_cls b hb h := by
    rw [cls_eq B hb]; exact (setting B hQ).Det_out hb ((setting B hQ).adm_out hb h)
  det_cof A c z hp hs hc := by
    have h0 := (notMem_of_span (primeTo_iff.1 hs.2.2)).1
    rw [cls_eq B h0]
    exact (setting B hQ).Det_cof hp.1.1 (fun v hv => (suppA hp).2 v fun h => hv (B.S_sub h))
      rfl h0 hc

theorem rank_le {F : Z.k} (hZ : Z.Reduced Z.S) (hF : FamSigns Z F) :
    2 ≤ Z.S.card + nInf F := by
  have h1 : 2 ≤ Z.nInf + Z.S.card := by rcases hZ.2 with h | h | h <;> omega
  have h2 : Z.nInf ≤ nInf F := by
    rw [Alg.nInf, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun w => ⟨w.1, ?_⟩) fun _ _ e =>
      Subtype.ext (congrArg (fun w : {w // SplitInf w F} => w.1) e)
    exact w.1.isReal_or_isComplex.symm.imp_right fun hr => (hF w.1 hr).2 w.2
  omega

/-- **Lemma 5.** -/
theorem shallowUnit (hZ : Z.Reduced Z.S) (hC : SqCriteria Z.k) : B.ShallowUnit := by
  intro hD m Qv hQ A c z hM hsp hcl
  have hs := setting B hQ
  obtain ⟨hz, ez, hh⟩ := hM.shaped
  obtain ⟨h0, hhT⟩ := notMem_of_span (primeTo_iff.1 hh)
  have hF : radF A c z ≠ 0 := mul_ne_zero hz h0
  have hF' : up z * up (famH A c z) ≠ 0 := coe_ne_zero' hF
  rw [cls_eq B hz, prodV_eq] at ez
  have hsq := hM.sqfree
  have hnt := hM.nontriv
  rw [cls_eq B hF] at hsq hnt
  have hcl' : Setting.CleanI B.T₀ Qv z (famH A c z) := fun e he hd => by
    have hadm : Adm' B.T₀ Qv (out B.T₀ z * out B.T₀ (famH A c z)) := by
      rw [← out_mul B.T₀ hz h0]
      exact hs.adm_out hF fun v hv => notMem_of_unitSq hz h0 (unitSq_iff.1 (hsp v hv).2)
    have hadm' := adm_iff.2 ((adm_iff.1 hadm).of_dvd he)
    have := hcl e (by rwa [cls_eq B (mul_ne_zero hz h0), out_mul _ hz h0])
      ((inD₀_iff B hadm'.1.1).2 ((hs.Det_zero_iff hadm').1 hd))
    rwa [cls_eq B hz, cls_eq B h0, cls_eq B (mul_ne_zero hz h0), out_mul _ hz h0] at this
  have hf := fam_of_int hs B.S_sub (fun q hq => (B.q₀_sub q hq).1) hM.params.1.1
    (suppA hM.params).2 hM.params.2.1 hz h0 rfl ez hhT (fun v hv => (hQ.2.1 v hv).2)
    (fun v hv => ⟨(hsp v hv).1, unitSq_iff.1 (hsp v hv).2⟩)
    (fun b hb h1 h2 => by
      obtain ⟨v, hv, h⟩ := hQ.2.2 b hb h1 h2
      exact ⟨v, hv, mt sqAt_iff.2 h⟩)
    (B.star_mem.imp_right fun ⟨q, hq, _, h⟩ => ⟨q, hq, h⟩) hcl'
  obtain ⟨s, v, hv, h1, -, h3⟩ := hf.lemma5_pow (not_isSquare_of_shape hF hsq hnt)
    (fun v hv => by
      obtain ⟨y, hy⟩ := (hC.hensel v _ hF').1 (hM.splitS v hv)
      exact splitAt_of hF' hy) (rank_le hZ hM.signs) B.δ.odd
  have hfit : B.δ.Fits (radF A c z) := fun q hq => by
    have hq0 := B.E_sub hq
    have hqT := (B.q₀_sub q hq0).1
    have e := ord_of_shape hz h0 hq0 hqT ez (hhT q hqT)
    change ord q (up (radF A c z)) = 1 at e
    refine ⟨(ord_coe_pos q hF).1 (by omega), fun h => ?_⟩
    have := (le_ord_coe_iff q hF 2).2 h
    omega
  have := hD _ hfit s.re s.im (sUnit_of h1)
  change B.δ.DeepUnit (up z * up (famH A c z)) (qpow (up z * up (famH A c z)) (s.re, s.im) _).1
    (qpow (up z * up (famH A c z)) (s.re, s.im) _).2 at this
  rw [qpow_eq] at this
  exact ⟨_, _, v, hv, this, shallowTr_of h3⟩

theorem api (hZ : Z.Reduced Z.S) (hC : SqCriteria Z.k) : B.Api :=
  ⟨shallowUnit B hZ hC, fun _ _ hQ => ⟨detector B hQ⟩⟩

end QuaternionKernel.Squares
