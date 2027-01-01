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

public import QuaternionKernel.Orbital.Bridge
public import QuaternionKernel.Orbital.Frame
public import QuaternionKernel.Orbital.Slice
public import QuaternionKernel.Iface.Walk

/-!
# Lemma 17 on the assembled walk

All embeddings of Lemma 15 live at the base vertex `o`. The elements produced are
conjugates of the images of `t` under the stabilizer of `o`.
-/

@[expose] public section

open NumberField QuaternionKernel.Hyperbolic

namespace QuaternionKernel.Orbital

noncomputable section

/-! ## The generator `A` -/

section Gen

variable {k : Type} [Field k] [NumberField k]

theorem intVal_of_mem_pow {v : Place k} {x : 𝓞 k} {n : ℕ} (h1 : x ∈ v.asIdeal ^ n)
    (h2 : x ∉ v.asIdeal ^ (n + 1)) : v.intValuation x = WithZero.exp (-(n : ℤ)) := by
  have hx : x ≠ 0 := by rintro rfl; exact h2 (zero_mem _)
  rw [← v.intValuation_le_pow_iff_mem] at h1 h2
  rw [v.intValuation_if_neg hx] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  rw [WithZero.exp_inj]
  push_cast at h1 h2
  omega

theorem val_four (v : Place k) : v.valuation k 4 = WithZero.exp (-(ord4 v : ℤ)) := by
  have h : v.valuation k 4 ≤ 1 := val_le_one_of_isIntegral v (isIntegral_natCast 4)
  have e := val_eq_exp (v := v) (x := (4 : k)) (by norm_num)
  rw [e, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  rw [e, ord4, Int.toNat_of_nonneg (by omega)]

end Gen

variable {Z : Setup}

theorem val_of_genAt {j : Z.Tv → ℕ} {A : 𝓞 Z.k} (h : GenAt Z j A) (i : Z.Tv) :
    i.1.valuation Z.k A = WithZero.exp (-(j i : ℤ)) * i.1.valuation Z.k 4 := by
  classical
  rw [GenAt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h
  rw [val_four, ← WithZero.exp_add, val_int, intVal_of_mem_pow (n := j i + ord4 i.1)]
  · congr 1; push_cast; ring
  · rw [← Ideal.dvd_span_singleton, h]; exact dvd_mul_right _ _
  · rw [← Ideal.dvd_span_singleton, h, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ i.1.ne_bot)]
    intro hd
    obtain ⟨i', hi', hd⟩ := i.1.prime.exists_mem_finset_dvd hd
    exact Finset.ne_of_mem_erase hi' (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext
      (associated_iff_eq.1 (i.1.prime.associated_of_dvd i'.1.prime
        (i.1.prime.dvd_of_dvd_pow hd)))).symm)

/-! ## Group identities -/

theorem val_conj (h g : Z.Gamma) :
    ((h * g * h⁻¹ : Z.Gamma) : Z.G).val = (h : Z.G).val * (g : Z.G).val * star (h : Z.G).val :=
  rfl

theorem tr_conj' (h g : Z.Gamma) : ((h * g * h⁻¹ : Z.Gamma) : Z.G).tr = (g : Z.G).tr :=
  tr_conj _ _

theorem conj_commute {Γ : Type} [Group Γ] {a b : Γ} (e : a * b = b * a) (h : Γ) :
    h * a * h⁻¹ * (h * b * h⁻¹) = h * b * h⁻¹ * (h * a * h⁻¹) := by
  calc h * a * h⁻¹ * (h * b * h⁻¹) = h * (a * b) * h⁻¹ := by group
    _ = h * (b * a) * h⁻¹ := by rw [e]
    _ = _ := by group

theorem commute_of_conj {Γ : Type} [Group Γ] {h g : Γ} (e : h * g * h⁻¹ = g) :
    h * g = g * h := mul_inv_eq_iff_eq_mul.1 e

theorem inv_conj_eq {Γ : Type} [Group Γ] (h g : Γ) : h⁻¹ * g * h = h⁻¹ * g * h⁻¹⁻¹ := by
  rw [inv_inv]

theorem smul_inv_conj {Γ X : Type} [Group Γ] [MulAction Γ X] (h g : Γ) (x : X) :
    h • (h⁻¹ * g * h) • x = g • h • x := by
  rw [smul_smul, smul_smul]; congr 1; group

theorem mu_conj (W : WalkSys Z) (T : ℕ) (h g : Z.Gamma) :
    W.μ T (h⁻¹ * g * h) = W.K T (h • W.Tr.base) (g • h • W.Tr.base) := by
  rw [W.μ_eq, ← smul_inv_conj h g, W.K_smul]

theorem mass_arith {κ₁ c c₃ δ n r N M : ℝ} (h1 : 0 ≤ κ₁) (h2 : 0 ≤ c)
    (h4 : 0 ≤ c₃ * δ) (h5 : 0 ≤ n) (h6 : 0 ≤ r) (hN : κ₁ * n ≤ N) (hM : c * r ≤ M) :
    κ₁ * c * c₃ * δ * (n * r) ≤ N * M * (c₃ * δ) :=
  calc κ₁ * c * c₃ * δ * (n * r) = κ₁ * n * (c * r) * (c₃ * δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hN hM (mul_nonneg h2 h6) ((mul_nonneg h1 h5).trans hN)) h4

/-! ## One member -/

/-- The properties of the elements produced by Lemma 17. -/
def Output (δ : Defect Z) (A c z : 𝓞 Z.k) (l : Z.Lev) (g : Z.Gamma) : Prop :=
  g ∈ Z.cong l ∧ (g : Z.G).tr = famTr A c z ∧
    ∀ x y : Z.k, δ.DeepUnit (radF A c z) x y →
      ∃ g' : Z.Gamma, g' * g = g * g' ∧ (g' : Z.G).tr = 2 * x

variable {L : Type} [Field L] [NumberField L] [_root_.Algebra Z.k L] {Q : Quad Z.k L}

/-- The image of `t` in `Γ`. -/
def toGamma (f : Fam Q) {ψ : L →ₐ[Z.k] Z.D} {m : 𝓞 Z.k}
    (hψ : ∀ y : 𝓞 L, ψ (toL Z.k L m * y) ∈ Z.O) (hA : Supp (Z.S : Set (Place Z.k)) f.A)
    (hm : m ∣ f.c) : Z.Gamma :=
  ⟨f.g ψ, f.g_mem ψ Z.isOrder hψ hA hm⟩

theorem conj_root (f : Fam Q) {ψ ψ' : L →ₐ[Z.k] Z.D} {g g' h : Z.Gamma}
    (hg : (g : Z.G) = f.g ψ) (hg' : (g' : Z.G) = f.g ψ') (e : h * g * h⁻¹ = g') :
    (h : Z.G).val * ψ f.r * star (h : Z.G).val = ψ' f.r := by
  refine conj_eq_of_conj (ψ := ψ) (ψ' := ψ') f.σ_t_ne h ?_ f.r
  have := val_conj h g
  rw [e, hg, hg'] at this
  exact this.symm

theorem exists_unit_of_conj (f : Fam Q) {ψ : L →ₐ[Z.k] Z.D} {g h : Z.Gamma}
    (hg : (g : Z.G) = f.g ψ) (e : h * g * h⁻¹ = g) (hh : (h : Z.G).val ∈ Z.O) :
    ∃ u ∈ Q.U1, ψ u = (h : Z.G).val := by
  have hcm := congrArg (fun e : Z.Gamma => (e : Z.G).val) (commute_of_conj e)
  simp only [Subgroup.coe_mul, SL1.val_mul, hg] at hcm
  exact Q.exists_U1_of_commute ψ Z.aniso Z.isOrder f.σ_t_ne hcm hh

theorem output_conj (δ : Defect Z) (f : Fam Q) {ψ : L →ₐ[Z.k] Z.D}
    (hψ : ∀ y : 𝓞 L, ψ (toL Z.k L δ.m₀ * y) ∈ Z.O) (hA : Supp (Z.S : Set (Place Z.k)) f.A)
    {l : Z.Lev} {d : 𝓞 Z.k} (hd : d ∈ l.1) (hm : δ.m₀ * d ∣ f.c) {g : Z.Gamma}
    (hg : (g : Z.G) = f.g ψ) (h : Z.Gamma) :
    Output δ f.A f.c f.z l (h * g * h⁻¹) := by
  refine ⟨conj_mem_congW ?_ h, ?_, fun x y ⟨⟨hn, hx⟩, hy⟩ => ?_⟩
  · obtain ⟨s, hs, hx⟩ := f.g_mem_cong ψ Z.isOrder hψ hA hd hm
      (f.g_mem ψ Z.isOrder hψ hA ((dvd_mul_right _ d).trans hm))
    change InIOS Z.O _ l.1 ((g : Z.G).val - 1)
    rw [hg]
    exact ⟨s, hs, hx⟩
  · rw [tr_conj', hg, f.tr_g]; rfl
  · have hr : f.r ^ 2 = algebraMap Z.k L (f.F : Z.k) := f.r_sq
    have hn' : x ^ 2 - (f.F : Z.k) * y ^ 2 = 1 := hn
    obtain ⟨s, hs, hadm⟩ := exists_adm_of_deep Q (F := f.F) f.nonsq hr δ.supp.1 hn' hx
      fun v hv => val_le_of_ordGe δ.supp.1 (hy v (δ.supp.2 v hv))
    obtain ⟨g', hg', hcm, htr⟩ := f.exists_commute ψ Z.isOrder hψ
      (by rw [Q.nm_qc f.nonsq hr, hn', map_one]) hs hadm
    let g₁ : Z.Gamma := ⟨g', hg'⟩
    have : g₁ * g = g * g₁ := Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hg]; exact hcm)
    exact ⟨h * g₁ * h⁻¹, conj_commute this h,
      (tr_conj' h g₁).trans (htr.trans (Q.tr_qc f.nonsq hr x y))⟩

theorem d_tree_eq (Tr : TreeSys Z) (f : Fam Q) {ψ : L →ₐ[Z.k] Z.D} {m : 𝓞 Z.k}
    (hψ : ∀ y : 𝓞 L, ψ (toL Z.k L m * y) ∈ Z.O) (hm : m ∣ f.c) {j : Z.Tv → ℕ}
    (hgen : GenAt Z j f.A) (hj : ∀ i, 1 ≤ j i)
    (hcz : ∀ i : Z.Tv, f.c ∉ i.1.asIdeal ∧ f.z ∉ i.1.asIdeal)
    {g : Z.Gamma} (hg : (g : Z.G) = f.g ψ) (i : Z.Tv) :
    Tr.d i Tr.o (g • Tr.o) = 2 * j i := by
  obtain ⟨hc, hz⟩ := hcz i
  obtain ⟨ht, s, hs, hsO⟩ := f.exists_scalar_mem ψ (hj i) hψ
    (fun h => hc (Ideal.mem_of_dvd _ hm h)) hc hz (val_of_genAt hgen i)
  rw [← hg] at ht hsO
  have ht0 : (g : Z.G).tr ≠ 0 := fun e => by
    rw [e, map_zero] at ht; exact WithZero.exp_ne_zero ht.symm
  have hs0 : (s : Z.k) ≠ 0 := fun e => by
    rw [e, map_zero] at hs; exact WithZero.exp_ne_zero hs.symm
  exact le_antisymm (Tr.d_le g i s _ hs0 (algebraMap_smul Z.k s (g : Z.G).val ▸ hsO)
    (ordv_eq hs).le) (Tr.le_d g i _ ht0 (ordv_eq (by rw [neg_neg]; exact ht)).le)

theorem mem_of_embeds {δ : Defect Z} (f : Fam Q) {ψ : L →ₐ[Z.k] Z.D}
    (h : δ.Embeds (f.F : Z.k) (ψ f.r)) (y : 𝓞 L) : ψ (toL Z.k L δ.m₀ * y) ∈ Z.O := by
  obtain ⟨a, b, e⟩ := Q.exists_qc f.nonsq f.r_sq (y : L)
  rw [Quad.map_toL, e, map_qc]
  exact h.2 a b (Q.qInt_of_isIntegral f.nonsq f.r_sq (e ▸ y.isIntegral_coe))

theorem under_split (f : Fam Q) (hs : FamSigns Z (f.F : Z.k)) (w : Z.Inf) :
    under Z.k ((f.split Z.toAlg (signs_iff hs)).pl w) = w.1 := under_above _

/-- The core of Lemma 17 for one member. -/
theorem exists_output (δ : Defect Z) (W : WalkSys Z) {T : ℕ} (hT : W.T₀ ≤ T)
    (f : Fam Q) (hs : FamSigns Z (f.F : Z.k)) (hA : Supp (Z.S : Set (Place Z.k)) f.A)
    {l : Z.Lev} {d : 𝓞 Z.k} (hd : d ∈ l.1) (hm : δ.m₀ * d ∣ f.c) {j : Z.Tv → ℕ}
    (hgen : GenAt Z j f.A) (hj : ∀ i, 1 ≤ j i)
    (hcz : ∀ i : Z.Tv, f.c ∉ i.1.asIdeal ∧ f.z ∉ i.1.asIdeal)
    (hwin : W.InWindow T (trT f.A f.c f.z))
    (P : Finset Z.D) (hP : ∀ r ∈ P, δ.Embeds (f.F : Z.k) r)
    (hdist : ∀ r ∈ P, ∀ r' ∈ P, ∀ g : Z.Gamma, (g : Z.G).val ∈ Z.O →
      (g : Z.G).val * r * star (g : Z.G).val = r' → r = r')
    (R : Finset (Z.Inf → ℝ))
    (hR : Separated ((f.split Z.toAlg (signs_iff hs)).lgGroup : Set (Z.Inf → ℝ)) (2 * W.ρ) R) :
    ∃ E : Finset Z.Gamma, (∀ e ∈ E, Output δ f.A f.c f.z l e) ∧
      P.card * R.card * (W.c₃ * W.dens T j) ≤ ∑ e ∈ E, W.μ T e := by
  let S := f.split Z.toAlg (signs_iff hs)
  choose ψ hψr using fun r : ↥P => Q.exists_hom f.nonsq f.r_sq (hP r r.2).1
  have hψ : ∀ r (y : 𝓞 L), ψ r (toL Z.k L δ.m₀ * y) ∈ Z.O := fun r =>
    mem_of_embeds f (by rw [hψr]; exact hP r r.2)
  have hm' := (dvd_mul_right _ d).trans hm
  let g : ↥P → Z.Gamma := fun r => toGamma f (hψ r) hA hm'
  have hg : ∀ r, (g r : Z.G) = f.g (ψ r) := fun _ => rfl
  choose fr hfr using fun r => exists_torusFlat S (under_split f hs) (ψ r) f.t_mul_σ f.σ_t_ne
  have hlw : ∀ w, (W.R w T : ℝ) ≤ |S.lg f.t w| ∧ |S.lg f.t w| ≤ W.R w T + 1 := fun w =>
    S.abs_lg_of_root f.t_mul_σ w (P := fun x => (W.R w T : ℝ) ≤ x ∧ x ≤ W.R w T + 1) (by
      rw [under_split f hs, f.tr_t]; exact hwin w)
  obtain ⟨E, hE, hmass⟩ := exists_mass_on_slice (Γ := Z.Gamma) (X := HArch Z.toAlg)
    (fun w x y => HInf.d x y w) (fun w x y z => dist_triangle _ _ _)
    (fun w x y => dist_comm _ _) (fun w h x y => d_smul_hArch _ _ _ _) (hO Z.toAlg)
    (fun h => h • W.Tr.o = W.Tr.o)
    (fun h h' a b => by
      rw [mul_smul, show h⁻¹ • W.Tr.o = W.Tr.o by rw [inv_smul_eq_iff, a], b])
    W.ρ_nonneg W.dense P.attach g
    (fun r => HInf.flat (fr r))
    (fun r _ w p q => by rw [HInf.d_flat, abs_sub_comm])
    (fun r _ r' _ h hh e => Subtype.ext (hdist r r.2 r' r'.2 h ((W.Tr.fix_iff h).1 hh) (by
      have := conj_root f (hg r) (hg r') e
      rwa [hψr, hψr] at this)))
    S.lgGroup
    (fun r _ h hh e => by
      obtain ⟨u, hu, hu'⟩ := exists_unit_of_conj f (hg r) e ((W.Tr.fix_iff h).1 hh)
      obtain ⟨h1, h2⟩ := hfr r u (Q.norm_of_mem hu)
      rw [show Q.toG (ψ r) u (Q.norm_of_mem hu) = h from SL1.ext hu'] at h1 h2
      exact ⟨_, ⟨u, hu, rfl⟩, fun p => by rw [← h2]; exact HInf.smul_flat h1 p⟩)
    R hR (W.μ T) (W.c₃ * W.dens T j)
    (fun r _ h hh p hp => by
      obtain ⟨h1, h2⟩ := hfr r f.t f.t_mul_σ
      rw [mu_conj]
      refine W.lower T hT j _ (g r) hh (d_tree_eq W.Tr f (hψ r) hm' hgen hj hcz (hg r))
        fun w => ?_
      obtain ⟨a1, a2⟩ := HInf.d_smul_near_flat h1 hp w
      rw [h2] at a1 a2
      obtain ⟨b1, b2⟩ := hlw w
      exact ⟨b1.trans a1, a2.trans (by linarith)⟩)
  refine ⟨E, fun e he => ?_, by rwa [Finset.card_attach] at hmass⟩
  obtain ⟨r, -, h, -, rfl⟩ := hE e he
  rw [inv_conj_eq]
  exact output_conj δ f (hψ r) hA hd hm (hg r) h⁻¹

/-! ## Lemma 17 -/

/-- **Lemma 17.** -/
theorem orbitalMass (B : Fixed Z) (horb : B.δ.ManyOrbits) (W : WalkSys Z) :
    OrbitalMass B W.toWalkData := by
  obtain ⟨κ₁, hκ₁, horb⟩ := horb
  obtain ⟨κ₀, hκ₀, hsep⟩ := exists_separated_lg Z.k (mul_nonneg zero_le_two W.ρ_nonneg)
  have hc₃ := W.c₃_pos
  have hκ : 0 < κ₁ * κ₀ * W.c₃ := by positivity
  refine ⟨κ₁ * κ₀ * W.c₃, W.T₀, hκ, fun T hT l j A c z hgen hj hc hmem hwin L _ _ _ hL => ?_⟩
  have hreg := (Units.regulator_pos L).le
  rcases le_or_gt 0 (W.dens T j) with hδ | hδ
  swap
  · refine ⟨∅, by simp, ?_⟩
    rw [Finset.sum_empty]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hκ.le hδ.le)
      (mul_nonneg (Nat.cast_nonneg _) hreg)
  obtain ⟨P, hPc, hP, hdist⟩ := horb _ (embeddable_of_member hmem) (fits_of_member hmem) L hL
  obtain ⟨hdeg, hF, r, hr⟩ := hL
  obtain ⟨Q⟩ := exists_quad hdeg
  obtain ⟨d, hd, hcd⟩ := Ideal.mem_span_singleton_mul.1 hc
  let f : Fam Q := ⟨A, c, z, r, hmem.params.1.1, hmem.params.2.1, hF, hr⟩
  obtain ⟨R, hR, hRc⟩ := hsep L Q _ (f.split Z.toAlg (signs_iff hmem.signs))
  obtain ⟨E, hE, hmass⟩ := exists_output B.δ W hT f hmem.signs hmem.params.1 hd ⟨1, by
      rw [mul_one]; exact hcd.symm⟩ hgen hj
    (fun i => ⟨hmem.params.2.2 i i.2, z_notMem hmem.shaped i.2⟩) hwin P hP hdist R hR
  exact ⟨E, hE, (mass_arith hκ₁.le hκ₀.le (mul_nonneg hc₃.le hδ) (Nat.cast_nonneg _) hreg
    hPc hRc).trans hmass⟩

end

end QuaternionKernel.Orbital
