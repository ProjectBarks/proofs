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

public import FunctionFieldKernel.Mass.Fam
public import FunctionFieldKernel.Mass.Num
public import FunctionFieldKernel.Crit.Criterion.Mass

/-!
# The supply of good elements
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace MassSupply

open KernelCore SquareClasses IsDedekindDomain Polynomial Filter
open scoped Classical

noncomputable section

section Mass

variable {Γ V : Type} [Group Γ] [MulAction Γ V] (M : Crit.Model Γ V)

/-- The mass of a set dominates the sum of `μ_T` over any finite subset. -/
theorem sum_le_mass (T : ℕ) {A : Set Γ} (E : Finset Γ) (hE : ∀ g ∈ E, g ∈ A) :
    ∑ g ∈ E, M.mu T g ≤ M.mass T A := by
  obtain ⟨F, hF⟩ := Crit.Criterion.exists_mu_supp M T
  have hF' : ∀ g, M.mu T g ≠ 0 → g ∈ F ∪ E := fun g h => Finset.mem_union_left _ (hF g h)
  rw [Crit.Criterion.mass_eq_sum M hF']
  calc ∑ g ∈ E, M.mu T g = ∑ g ∈ E, if g ∈ A then M.mu T g else 0 :=
        Finset.sum_congr rfl fun g hg => by simp [hE g hg]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun g _ _ => by
        split_ifs; exacts [Crit.Criterion.mu_nonneg M T g, le_rfl]

/-- Lower bound by the masses of finitely many pairwise disjoint subsets. -/
theorem sum_mass_le {ι : Type} (T : ℕ) {A : Set Γ} (Z : Finset ι) (B : ι → Set Γ)
    (hsub : ∀ i ∈ Z, B i ⊆ A) (hdisj : (Z : Set ι).PairwiseDisjoint B) :
    ∑ i ∈ Z, M.mass T (B i) ≤ M.mass T A := by
  obtain ⟨F, hF⟩ := Crit.Criterion.exists_mu_supp M T
  simp only [Crit.Criterion.mass_eq_sum M hF]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hg : ∃ i ∈ Z, g ∈ B i
  · obtain ⟨i, hi, hgi⟩ := hg
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hgi, hsub i hi hgi]
    · intro j hj hji
      have : g ∉ B j := fun hgj => Set.disjoint_left.1 (hdisj hi hj hji.symm) hgi hgj
      simp [this]
  · rw [Finset.sum_eq_zero fun i hi => by
      have : g ∉ B i := fun h => hg ⟨i, hi, h⟩
      simp [this]]
    split_ifs; exacts [Crit.Criterion.mu_nonneg M T g, le_rfl]

end Mass

section Gen

variable {K : Type} [Field K] [FFld K] [RatF K]

theorem one_lt_nrm {f : Pol K} (h : 0 < f.natDegree) : 1 < Polys.nrm f :=
  one_lt_pow₀ (by exact_mod_cast Polys.two_le_qq (F := Fq K)) h.ne'

theorem nrm_le {f : Pol K} {s n : ℕ} {η : ℝ} (hf : f.natDegree ≤ s)
    (h : (s : ℝ) ≤ n * (1 + η)) : Polys.nrm f ≤ cellSize K n ^ (1 + η) :=
  Polys.Cfg.nrm_le ((Nat.cast_le.2 hf).trans h)

theorem famTr_inj {A c z z' : OInt K} (hA : A ≠ 0) (hc : c ≠ 0)
    (h : famTr A c z = famTr A c z') : z = z' := by
  have hA' := coe_ne_zero' hA
  have hc' := coe_ne_zero' hc
  have h4 : (4 : K) * up c ^ 2 ≠ 0 := mul_ne_zero four_ne (pow_ne_zero _ hc')
  exact OInt.coe_injective (mul_left_cancel₀ h4 ((div_left_inj' hA').1 (add_left_cancel h)))

end Gen

variable {Z : Setup} {B : Fixed Z} {Qv : Finset (Pl Z.k)}

namespace Fix

variable (G : Fix B Qv)

/-- The index of the finite tree. -/
def tp : {v // v ∈ Z.S} := ⟨G.p, G.mem_S.2 rfl⟩

theorem univ_eq : (Finset.univ : Finset {v // v ∈ Z.S}) = {G.tp} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun v _ => Subtype.ext (G.mem_S.1 v.2)⟩

theorem genAt (j : Z.Tv → ℕ) : GenAt Z j (ofPoly (gen G.p ^ j (some G.tp))) := by
  rw [GenAt, G.univ_eq, Finset.prod_singleton, ← idl, idl_pow, idl_gen]; rfl

theorem sz (j : Z.Tv → ℕ) : treeSz Z j =
    (qcard Z.k : ℝ) ^ (j none + j (some G.tp) * (gen G.p).natDegree) := by
  rw [treeSz, Fintype.prod_option, G.univ_eq, Finset.prod_singleton, pow_add, mul_comm _ (gen _).natDegree,
    pow_mul]
  congr 2
  change ((Ideal.absNorm G.p.asIdeal : ℕ) : ℝ) = _
  rw [← idl_gen, absNorm_idl (gen_ne _)]; push_cast; rfl

variable {G} {j : Z.Tv → ℕ} {c z : Pol Z.k}

theorem Mem.disp (H : G.Mem (j (some G.tp)) (j none) c z) (V : G.Var (j (some G.tp)) c) :
    DispAt Z j (ofPoly (gen G.p ^ j (some G.tp))) (ofPoly c) (ofPoly z) := by
  have hA : gen G.p ^ j (some G.tp) ≠ 0 := pow_ne_zero _ (gen_ne _)
  refine ⟨ofPoly_eq_zero.not.2 H.mz.ne_zero, ?_⟩
  rintro (_ | v)
  · refine (ordInf_ratio hA V.mc.ne_zero H.mz.ne_zero).trans ?_
    have := H.dz
    rw [natDegree_pow]; omega
  · obtain rfl : v = G.tp := Subtype.ext (G.mem_S.1 v.2)
    refine (ord_ratio' hA V.mc.ne_zero H.mz.ne_zero G.p).trans ?_
    rw [Polys.ord_eq_zero V.mc.ne_zero V.nc, Polys.ord_eq_zero H.mz.ne_zero H.nP, Polys.ord_pow,
      Polys.ord_self (isPl_gen _)]; simp

theorem Mem.degz (H : G.Mem (j (some G.tp)) (j none) c z) {n : ℕ}
    (hn : n + (modu B Qv).deg + 2 * c.natDegree = j none + j (some G.tp) * (gen G.p).natDegree) :
    n ≤ (Polys.part (md B.T₀) z).natDegree := by
  have hp := (Polys.part_monic (md B.T₀ : Pol Z.k) z).ne_zero
  have e := H.shape H.mz.ne_zero fun _ _ => rfl
  have e' := H.clsz
  rw [cls_eq B (ofPoly_eq_zero.not.2 H.mz.ne_zero)] at e'
  rw [e', ← idl_md, ← idl_mul] at e
  have e2 := eq_of_monic_of_associated H.mz ((md B.q₀).monic.mul (Polys.part_monic _ _))
    (associated_of_dvd_dvd (idl_dvd.1 (dvd_of_eq e)) (idl_dvd.1 (dvd_of_eq e.symm)))
  have d1 := congrArg natDegree e2
  rw [natDegree_mul (md B.q₀).ne hp] at d1
  have d2 : (md B.q₀).deg ≤ (modu B Qv).deg := by rw [modu, Polys.Mon.deg_mul]; omega
  change _ = (md B.q₀).deg + _ at d1
  have := H.dz
  omega

theorem Mem.member (H : G.Mem (j (some G.tp)) (j none) c z) (V : G.Var (j (some G.tp)) c)
    (hC : SqCriteria Z.k) (hP : FamParams Z (ofPoly (gen G.p ^ j (some G.tp))) (ofPoly c))
    (hs : Squarefree (B.cls (radF (ofPoly (gen G.p ^ j (some G.tp))) (ofPoly c) (ofPoly z))))
    (hpos : 0 < (Polys.f₂ (gen G.p ^ j (some G.tp)) c z).natDegree) :
    B.Member (ofPoly (gen G.p ^ j (some G.tp))) (ofPoly c) (ofPoly z) where
  params := hP
  shaped := H.shaped V
  sqfree := hs
  nontriv := by
    rw [cls_F (H.shaped V), famH_eq, H.clsh V]
    intro e
    have h1 : idl (Polys.f₂ (gen G.p ^ j (some G.tp)) c z) ∣ idl 1 := by
      rw [idl_one, ← e]; exact dvd_mul_left _ _
    have := natDegree_le_of_dvd (idl_dvd.1 h1) one_ne_zero
    rw [natDegree_one] at this; omega
  splitS v hv := by
    obtain rfl := G.mem_S.1 hv
    rw [radF_eq]; exact ((hC.unitSq _ (two_notMem _) _).1 (H.sqP V)).2
  signs := by rw [FamSigns, radF_eq]; exact H.inf

end Fix

/-- **The supply of good elements.** -/
theorem mass : KernelCore.Contract.Mass := by
  intro Z hZ _ hC hcl B hD hApi m _ hcnt W hW Qv hQ
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hZ.2.1
  let G : Fix B Qv := ⟨p, hp, fun v hv => (hQ.2.1 v hv).1⟩
  obtain ⟨c₉, η, e₉, hc₉, hη, hcnt⟩ := hcnt
  obtain ⟨X₀, hX₀⟩ := hcnt Qv hQ _ (goodModulus B Qv)
  obtain ⟨κ, T₀, hκ, hW⟩ := hW
  obtain ⟨c₅, e₅, hc₅, hcl⟩ := hcl
  let N : Num := ⟨qcard Z.k, W.a, η, X₀, (cfix B Qv).deg, (modu B Qv).deg, (gen p).natDegree,
    c₉, e₉, W.c, W.e, κ, c₅, e₅⟩
  have P : N.Pos := ⟨by change (2 : ℝ) ≤ qcard Z.k; exact_mod_cast Polys.two_le_qq (F := Fq Z.k),
    W.a_pos, hη, hc₉, W.c_pos, hκ, hc₅⟩
  obtain ⟨ε₁, hε, hn⟩ := Num.exists_n P
  obtain ⟨C₃, hC₃, hbd⟩ := Num.exists_C P
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hn.and hbd).and
    (eventually_ge_atTop (max T₀ W.T₀)))
  refine ⟨ε₁, C₃, T₁, hε, hC₃, fun T hT l hl => ?_⟩
  obtain ⟨⟨hn, hbd⟩, hT'⟩ := hT₁ T hT
  have hTw : W.T₀ ≤ T := le_of_max_le_right hT'
  set i := W.j T none with hi
  set j := W.j T (some G.tp) with hj
  set dl := (ig l.1).deg with hdl
  have hlog : logLev l = dl * Real.log N.q := by
    rw [logLev, levSize, ← idl_ig l.2.1, absNm_idl (ig l.1).ne, Polys.nrm, Real.log_pow]; rfl
  obtain ⟨hi1, hiT, hia⟩ := W.far T hTw none
  obtain ⟨hj1, hjT, -⟩ := W.far T hTw (some G.tp)
  rw [hlog] at hl ⊢
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn i j dl hia hl
  have hbd' := hbd i j dl
  set n := N.n i j dl with hndef
  have hdc : (G.cof l : Pol Z.k).natDegree = N.k₀ + dl := G.deg_cof l
  have hn1' : n + (modu B Qv).deg + 2 * (G.cof l : Pol Z.k).natDegree =
      i + j * (gen G.p).natDegree := by rw [hdc]; exact hn1
  have V := G.var l hj1
  have hP := G.params l j
  obtain ⟨z₀, hz₀⟩ := G.exists_cell V hi1 hn1'
  have hcell : ∀ z ∈ cell (ofPoly (modu B Qv : Pol Z.k)) (ofPoly z₀) n,
      ∃ w, z = ofPoly w ∧ G.Mem j i (G.cof l) w := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, by rw [ofPoly_add, ofPoly_mul, ofPoly_toPoly], hz₀ _ hu⟩
  have hsz : ∀ w, G.Mem j i (G.cof l) w → (Polys.f₂ (gen G.p ^ j) (G.cof l) w).natDegree =
      N.s i j := fun w H => H.dh
  obtain ⟨U, hU, hcard, hgood⟩ := hX₀ _ _ _ n hn3 hP fun z hz => by
    obtain ⟨w, rfl, H⟩ := hcell z hz
    have d1 := H.degz (j := W.j T) hn1'
    have d2 := natDegree_le_of_dvd (Polys.part_dvd (md B.T₀ : Pol Z.k) w) H.mz.ne_zero
    have d3 := H.dz
    have d4 := hsz w H
    have d5 : (Polys.f₂ (gen G.p ^ j) (G.cof l) w).natDegree = w.natDegree + 2 * _ :=
      H.dh.trans H.dz.symm
    refine ⟨H.shaped V, H.splits V, ?_⟩
    rw [Fix.famH_eq, H.clsz, H.clsh V, absNm_idl (Polys.part_monic _ _).ne_zero,
      absNm_idl H.mh.ne_zero]
    exact ⟨one_lt_nrm (by omega), nrm_le (by omega) hn4, one_lt_nrm (by omega),
      nrm_le d4.le hn4⟩
  have hdens := W.dens_ge T hTw
  rw [G.sz] at hdens
  have hdens0 : 0 ≤ W.dens T := le_trans (by have := W.c_pos; positivity) hdens
  refine (hbd' _ _ hiT hjT hn1 hn2 hcard hdens).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum (g := fun z => W.M.mass T {g ∈ GoodSet Qv l |
    (g : Z.G).tr = famTr (ofPoly (gen G.p ^ j)) (ofPoly (G.cof l : Pol Z.k)) z})
    fun z hz => ?_).trans (sum_mass_le W.M T U _ (fun _ _ _ h => h.1) fun z _ z' _ hne =>
      Set.disjoint_left.2 fun g h1 h2 => hne (famTr_inj hP.1.1 hP.2.1 (h1.2.symm.trans h2.2)))
  obtain ⟨w, rfl, H⟩ := hcell z (hU hz)
  obtain ⟨hs, hcln⟩ := hgood _ hz
  have hmem := H.member (j := W.j T) V hC hP hs (by rw [H.dh]; omega)
  obtain ⟨x, y, v, hv, hu, hsh⟩ := hApi.1 hD m Qv hQ _ _ _ hmem (H.splits V) hcln
  have hsqf := H.sqf V hs
  have hns : ¬ IsSquare (up (radF (ofPoly (gen G.p ^ j)) (ofPoly (G.cof l : Pol Z.k))
      (ofPoly w))) := by
    have hF : radF (ofPoly (gen G.p ^ j)) (ofPoly (G.cof l : Pol Z.k)) (ofPoly w) ≠ 0 := by
      rw [Fix.radF_eq]; exact ofPoly_eq_zero.not.2 H.F0
    have := hmem.nontriv
    rw [cls_eq B hF] at this hs
    exact not_isSquare_of_shape hF hs this
  obtain ⟨Q⟩ := nonempty_quadField hns
  obtain ⟨E, hE, hmass⟩ := hW T (le_of_max_le_left hT') l _ _ _ (G.genAt _)
    (H.disp (j := W.j T) V) (G.cof_mem l) hmem Q.L Q.isQuad Q.compat
  have hb := hcl Q.L _ Q.isQuad Q.compat (by rw [Fix.radF_eq]; exact squarefree_ofPoly hsqf)
    hmem.signs
  have dF : (w * Polys.f₂ (gen G.p ^ j) (G.cof l) w).natDegree = 2 * (N.s i j - (N.k₀ + dl)) := by
    have := H.dF
    rw [hdc] at this
    change _ = 2 * (i + j * (gen p).natDegree - _)
    change _ = 2 * (i + j * (gen p).natDegree) at this
    omega
  have ea : absNm (idl (w * Polys.f₂ (gen G.p ^ j) (G.cof l) w)) = N.q ^ (2 * (N.s i j - (N.k₀ + dl))) := by
    rw [absNm_idl H.F0, Polys.nrm, dF]; rfl
  have ed : pdeg (radF (ofPoly (gen G.p ^ j)) (ofPoly (G.cof l : Pol Z.k)) (ofPoly w)) =
      2 * (N.s i j - (N.k₀ + dl)) := by rw [Fix.radF_eq, pdeg, toPoly_ofPoly, dF]
  rw [idl, ← Fix.radF_eq] at ea
  rw [ea, ed] at hb
  refine le_trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hκ.le hdens0)) (hmass.trans
    (sum_le_mass W.M T E fun g hg => ?_))
  obtain ⟨h1, h2, h3⟩ := hE g hg
  obtain ⟨s, hs1, hs2⟩ := h3 x y hu
  exact ⟨⟨h1, s, hs1.symm, v, hv, by rw [Shallow, hs2]; exact hsh⟩, h2⟩

end

end MassSupply
