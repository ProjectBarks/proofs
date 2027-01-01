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

public import FunctionFieldKernel.Mass.Idl

/-!
# The count of clean pairs in the shared vocabulary
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.all false
set_option linter.style.openClassical false

namespace MassSupply

open KernelCore SquareClasses IsDedekindDomain Polynomial
open scoped Classical

noncomputable section

/-- Choose `m` so that `b / 2^m ≤ θ`. -/
theorem exists_m (b : ℝ) (m₀ : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ m, m₀ < m ∧ ∀ g : ℝ, 0 < g → (2 : ℝ) ^ m ≤ b * g → 1 / g ≤ θ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b / θ) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨max m m₀ + 1, by omega, fun g hg h => ?_⟩
  have h1 : (2 : ℝ) ^ m ≤ 2 ^ (max m m₀ + 1) := pow_le_pow_right₀ one_le_two (by omega)
  rw [div_lt_iff₀ hθ] at hm
  rw [div_le_iff₀ hg]
  by_contra hc
  have h2 : θ * g < 1 := not_le.1 hc
  have h3 : (2 : ℝ) ^ m * θ ≤ b * (θ * g) := by nlinarith
  rcases le_or_gt b 0 with hb | hb
  · nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) m]
  · nlinarith

section Gen

variable {K : Type} [Field K] [FFld K] [RatF K]

/-- An irreducible polynomial is associated to the generator of a place. -/
theorem exists_pl {p : Pol K} (hp : Irreducible p) : ∃ v : Pl K, Associated (gen v) p := by
  have ha := Polys.Mon.assoc hp.ne_zero
  have hw : Polys.IsPl (Polys.Mon.of p : Pol K) := ⟨ha.symm.irreducible hp, (Polys.Mon.of p).monic⟩
  exact ⟨plOf hw, by rwa [gen_plOf]⟩

theorem toPoly_add (a b : OInt K) : toPoly (a + b) = toPoly a + toPoly b := map_add _ _ _
theorem toPoly_mul (a b : OInt K) : toPoly (a * b) = toPoly a * toPoly b := map_mul _ _ _
theorem toPoly_pow (a : OInt K) (n : ℕ) : toPoly (a ^ n) = toPoly a ^ n := map_pow _ _ _

theorem mem_cell {M z₀ : OInt K} {n : ℕ} {u : Pol K} (hu : u ∈ Polys.low n) :
    z₀ + M * ofPoly u ∈ cell M z₀ n := ⟨ofPoly u, by simpa using Polys.mem_low.1 hu, rfl⟩

theorem five_le_nrm {p : Pol K} (hp : Irreducible p) : 5 ≤ Polys.nrm p := by
  have h5 : (5 : ℝ) ≤ Nat.card (Fq K) := by exact_mod_cast five_le_qcard K
  exact h5.trans (le_self_pow₀ (by linarith) hp.natDegree_pos.ne')

end Gen

variable {Z : Setup} {B : Fixed Z} {Qv : Finset (Pl Z.k)} {M : OInt Z.k}

theorem dvd_M (hM : B.GoodModulus Qv M) (v : Pl Z.k) :
    gen v ∣ toPoly M ↔ v ∈ B.T₀ ∨ v ∈ Qv := (mem_iff_dvd' v M).symm.trans (hM.2.1 v)

theorem primeTo_part (hM : B.GoodModulus Qv M) (D : B.Det Qv) {f : Pol Z.k} (hf : f ≠ 0)
    (h : IsCoprime f (toPoly M)) : PrimeTo D.excl (idl f) :=
  primeTo_of_cop hf (fun v hv => (dvd_M hM v).2 ((D.mem_excl v).1 hv)) h

theorem unitMod_of (D : B.Det Qv) {f : Pol Z.k} (h : ∀ v ∈ Qv, ¬ gen v ∣ f) :
    UnitMod D.D.V (ofPoly f) := by
  rw [D.V_eq, unitMod_iff]; exact fun v hv => (mem_iff_dvd v f).not.2 (h v hv)

theorem not_dvd_Qv (hM : B.GoodModulus Qv M) {f : Pol Z.k} (hf : f ≠ 0)
    (h : IsCoprime f (toPoly M)) : ∀ v ∈ Qv, ¬ gen v ∣ f := fun v hv h1 =>
  (cop_iff hf).1 h v h1 ((dvd_M hM v).2 (Or.inr hv))

/-- The detector of an admissible set, on the polynomials prime to `M`. -/
def detector (hM : B.GoodModulus Qv M) (D : B.Det Qv) : Polys.Detector (Fq Z.k) D.D.G where
  V := toPoly M
  W := toPoly M
  V_ne := by simpa using hM.1
  W_ne := by simpa using hM.1
  supp _ _ h := h
  det f := D.D.det (idl f)
  mul a b ha hb ca cb := by
    rw [idl_mul]; exact D.D.det_mul _ _ (primeTo_part hM D ha.ne_zero ca)
      (primeTo_part hM D hb.ne_zero cb)
  two := D.D.two
  congr a b ha hb ca cb _ h := by
    rw [idl, D.D.det_span _ (primeTo_part hM D ha.ne_zero ca), idl,
      D.D.det_span _ (primeTo_part hM D hb.ne_zero cb)]
    refine D.D.chi_congr _ _ (unitMod_of D (not_dvd_Qv hM ha.ne_zero ca)) ?_
    rw [D.V_eq, ← ofPoly_sub, ← idl_md, mem_idl]
    exact dvd_md_of fun v hv => ((dvd_M hM v).2 (Or.inr hv)).trans h

theorem thin (hM : B.GoodModulus Qv M) (D : B.Det Qv) :
    (detector hM D).Thin (1 / Nat.card D.D.G) := by
  have hM' : toPoly M ≠ 0 := by simpa using hM.1
  refine (detector hM D).thin_of_surj (fun a b ha hb ca cb h => ?_) fun x => ?_
  · rw [show (detector hM D).det a = D.D.det (idl a) from rfl,
      show (detector hM D).det b = D.D.det (idl b) from rfl, idl,
      D.D.det_span _ (primeTo_part hM D ha.ne_zero ca), idl,
      D.D.det_span _ (primeTo_part hM D hb.ne_zero cb)]
    refine D.D.chi_congr _ _ (unitMod_of D (not_dvd_Qv hM ha.ne_zero ca)) ?_
    rw [D.V_eq, ← ofPoly_sub, ← idl_md, mem_idl]
    exact dvd_md_of fun v hv => ((dvd_M hM v).2 (Or.inr hv)).trans h
  obtain ⟨a, ha, rfl⟩ := D.D.chi_surj x
  rw [D.V_eq, unitMod_iff] at ha
  obtain ⟨y, hy⟩ := Polys.crt_many (gens (B.T₀ ∪ Qv)) isPl_gens
    fun w => if w ∈ gens Qv then toPoly a else 1
  obtain ⟨c, hc, hcy⟩ := Polys.exists_monic_congr (Polys.Mon.of (toPoly M)) y
  rw [(Polys.Mon.assoc hM').dvd_iff_dvd_left] at hcy
  have key : ∀ v, v ∈ B.T₀ ∨ v ∈ Qv → gen v ∣ c - if v ∈ Qv then toPoly a else 1 := fun v hv => by
    have h1 := hy (gen v) (Finset.mem_image_of_mem _ (Finset.mem_union.2 hv))
    simp only [gens, gen_inj.mem_finset_image] at h1
    convert dvd_add (((dvd_M hM v).2 hv).trans hcy) h1 using 1; ring
  have hQ : ∀ v ∈ Qv, gen v ∣ c - toPoly a := fun v hv => by
    simpa [hv] using key v (Or.inr hv)
  have hcop : IsCoprime c (toPoly M) := (cop_iff hc.ne_zero).2 fun v h1 h2 => by
    have hv := (dvd_M hM v).1 h2
    have h3 := (dvd_sub_right h1).1 (key v hv)
    split_ifs at h3 with hv'
    · exact ha v hv' ((mem_iff_dvd' v a).2 h3)
    · exact (isPl_gen v).1.not_isUnit (isUnit_of_dvd_one h3)
  refine ⟨c, hc, hcop, ?_⟩
  change D.D.det (idl c) = _
  rw [idl, D.D.det_span _ (primeTo_part hM D hc.ne_zero hcop)]
  refine D.D.chi_congr _ _ (unitMod_of D (not_dvd_Qv hM hc.ne_zero hcop)) ?_
  rw [D.V_eq, ← idl_md, ← ofPoly_toPoly a, ← ofPoly_sub, mem_idl]
  exact dvd_md_of hQ

section
variable {A c z : OInt Z.k}

theorem h_ne (hs : B.Shaped A c z) : famH A c z ≠ 0 := fun e =>
  hs.2.2.1 (Ideal.span_singleton_eq_bot.2 e)

theorem cls_F (hs : B.Shaped A c z) : B.cls (radF A c z) = B.cls z * B.cls (famH A c z) := by
  rw [radF, cls_eq B (mul_ne_zero hs.1 (h_ne hs)), cls_eq B hs.1, cls_eq B (h_ne hs),
    out_mul _ hs.1 (h_ne hs)]

theorem notMem_Qv (hs : B.Shaped A c z) (hsp : FamSplits Qv A c z) {v : Pl Z.k} (hv : v ∈ Qv) :
    z ∉ v.asIdeal ∧ famH A c z ∉ v.asIdeal := by
  have eF : up (radF A c z) = up z * up (famH A c z) := map_mul _ _ _
  have h := notMem_of_unitSq hs.1 (h_ne hs) (unitSq_iff.1 (show KernelCore.UnitSq v (up z * up (famH A c z)) from eF ▸ (hsp v hv).2))
  exact ⟨fun h' => h (Ideal.mul_mem_right _ _ h'), fun h' => h (Ideal.mul_mem_left _ _ h')⟩

theorem cls_eq_part (hM : B.GoodModulus Qv M) {b : OInt Z.k} (hb : b ≠ 0)
    (hQ : ∀ v ∈ Qv, b ∉ v.asIdeal) : B.cls b = idl (Polys.part (toPoly M) (toPoly b)) := by
  rw [cls_eq B hb]
  conv_lhs => rw [← ofPoly_toPoly b]
  exact out_eq_part (by simpa using hb) (fun v hv => (dvd_M hM v).2 (Or.inl hv)) fun v hv hT =>
    (mem_iff_dvd' v b).not.1 (hQ v (((dvd_M hM v).1 hv).resolve_left hT))

theorem inD₀_F (hs : B.Shaped A c z) (hsp : FamSplits Qv A c z) :
    B.InD₀ Qv (B.cls (radF A c z)) := by
  have hF : radF A c z ≠ 0 := mul_ne_zero hs.1 (h_ne hs)
  rw [cls_eq B hF]
  exact (inD₀_iff B (out_ne _ _)).2 ⟨_, rep_out hF, fun v hv =>
    (unitSq_iff.1 (hsp v hv).2).sqAt v⟩

end

/-- **Proposition 10.** -/
theorem clean : KernelCore.Contract.Clean := by
  intro Z _ _ B hApi
  obtain ⟨θ, c₉, η, hθ, hc₉, hη, H⟩ := Polys.clean_fam (Fq Z.k)
  obtain ⟨m, hmr, hmθ⟩ := exists_m (2 ^ B.r) B.r hθ
  refine ⟨m, hmr, c₉, η, 12, hc₉, hη, fun Qv hQ M hM => ?_⟩
  obtain ⟨D⟩ := hApi.2 m Qv hQ
  have hcard : 1 / (Nat.card D.D.G : ℝ) ≤ θ := hmθ _ (by exact_mod_cast Nat.card_pos)
    (by rw [← hQ.1, Nat.card_eq_fintype_card]; exact_mod_cast D.card)
  obtain ⟨X₀, hX₀⟩ := H (detector hM D) _ (toPoly M) (by positivity) hcard (thin hM D)
    fun _ _ h => h
  refine ⟨X₀, fun A c z₀ n hX hP hΞ => ?_⟩
  let I := Polys.std (toPoly M) (toPoly A) (toPoly c) (toPoly z₀) n
  let zz : Pol Z.k → OInt Z.k := fun u => z₀ + M * ofPoly u
  have e1 : ∀ u, I.f₁ u = toPoly (zz u) := fun u => by
    simp only [zz, toPoly_add, toPoly_mul, toPoly_ofPoly]; rfl
  have e2 : ∀ u, I.f₂ u = toPoly (famH A c (zz u)) := fun u => by
    rw [Polys.std_f₂, famH, toPoly_add, toPoly_mul, toPoly_pow, ← e1]; rfl
  have hcell := fun u (hu : u ∈ Polys.low n) => hΞ (zz u) (mem_cell hu)
  have pz : ∀ u ∈ Polys.low n, B.cls (zz u) = idl (Polys.part (toPoly M) (I.f₁ u)) := fun u hu => by
    rw [e1]; exact cls_eq_part hM (hcell u hu).1.1 fun v hv =>
      (notMem_Qv (hcell u hu).1 (hcell u hu).2.1 hv).1
  have ph : ∀ u ∈ Polys.low n, B.cls (famH A c (zz u)) = idl (Polys.part (toPoly M) (I.f₂ u)) :=
    fun u hu => by
    rw [e2]; exact cls_eq_part hM (h_ne (hcell u hu).1) fun v hv =>
      (notMem_Qv (hcell u hu).1 (hcell u hu).2.1 hv).2
  have pF : ∀ u ∈ Polys.low n, B.cls (radF A c (zz u)) =
      idl (Polys.part (toPoly M) (I.f₁ u) * Polys.part (toPoly M) (I.f₂ u)) := fun u hu => by
    rw [cls_F (hcell u hu).1, pz u hu, ph u hu, idl_mul]
  have copF : ∀ u, IsCoprime (Polys.part (toPoly M) (I.f₁ u) * Polys.part (toPoly M) (I.f₂ u))
      (toPoly M) := fun u => (Polys.part_cop _ _).mul_left (Polys.part_cop _ _)
  have neF : ∀ u, Polys.part (toPoly M) (I.f₁ u) * Polys.part (toPoly M) (I.f₂ u) ≠ 0 := fun u =>
    mul_ne_zero (Polys.part_monic _ _).ne_zero (Polys.part_monic _ _).ne_zero
  have det2 : ∀ u ∈ Polys.low n, (detector hM D).det (Polys.part I.M (I.f₂ u)) = 0 := fun u hu => by
    change D.D.det (idl (Polys.part (toPoly M) (I.f₂ u))) = 0
    rw [← ph u hu]
    exact D.det_cof A c _ hP (hcell u hu).1 fun v hv => ((hcell u hu).2.1 v hv).1
  obtain ⟨U, hU, hcard, hgood⟩ := hX₀ I rfl hX
    { toHyp := Polys.std_hyp (fun p hp h => absurd h (not_lt.2 (five_le_nrm hp)))
        (fun p hp h => by
          obtain ⟨v, hv⟩ := exists_pl hp
          refine hv.dvd_iff_dvd_left.1 ((dvd_M hM v).2 (Or.inl (B.S_sub ?_)))
          by_contra hvS
          exact (suppA hP).2 v hvS ((mem_iff_dvd' v A).2 (hv.dvd.trans h)))
        fun u hu => by
          have h1 : I.f₁ u ≠ 0 := by rw [e1]; simpa using (hcell u hu).1.1
          have h2 : I.f₂ u ≠ 0 := by rw [e2]; simpa using h_ne (hcell u hu).1
          rw [Polys.std_f₂] at h2
          exact ⟨h1, h2⟩
      le₁ := fun u hu => by
        have := (hcell u hu).2.2.2.1
        rwa [pz u hu, absNm_idl (Polys.part_monic _ _).ne_zero] at this
      le₂ := fun u hu => by
        have := (hcell u hu).2.2.2.2.2
        rwa [ph u hu, absNm_idl (Polys.part_monic _ _).ne_zero] at this
      det₁ := fun u hu => by
        have h0 := (D.det_zero _ (primeTo_part hM D (neF u) (copF u))).2
          (pF u hu ▸ inD₀_F (hcell u hu).1 (hcell u hu).2.1)
        have h1 := (detector hM D).mul _ _ (Polys.part_monic (toPoly M) (I.f₁ u))
          (Polys.part_monic (toPoly M) (I.f₂ u)) (Polys.part_cop _ _) (Polys.part_cop _ _)
        have h2 : (detector hM D).det (Polys.part (toPoly M) (I.f₂ u)) = 0 := det2 u hu
        rw [h2, add_zero] at h1
        exact h1.symm.trans h0
      det₂ := det2 }
  have hinj : Function.Injective zz := fun u w h =>
    (RatF.poly (k := Z.k)).injective (mul_left_cancel₀ hM.1 (add_left_cancel h))
  refine ⟨U.image zz, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
    exact mem_cell (hU hu)
  · rw [Finset.card_image_of_injective _ hinj]; exact hcard
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨hsq, hcl⟩ := hgood u hu
  have hu' := hU hu
  rw [pF u hu']
  refine ⟨squarefree_idl (neF u) hsq, fun e he h0 => ?_⟩
  have e0 : B.cls (zz u * famH A c (zz u)) = _ := pF u hu'
  rw [e0] at he ⊢
  rw [pz u hu', ph u hu']
  have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero (idl_ne (neF u)) he
  rw [← idl_ig he0] at he h0 ⊢
  have hd := idl_dvd.1 he
  have := hcl _ (ig e).monic hd ((D.det_zero _ (primeTo_part hM D (ig e).ne
    ((copF u).of_isCoprime_of_dvd_left hd))).2 h0)
  rcases this with h | h | h | h <;> rw [h]
  · exact Or.inl idl_one
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

end

end MassSupply
