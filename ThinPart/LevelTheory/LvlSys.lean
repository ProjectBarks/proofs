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

public import ThinPart.LevelTheory.LatPow

@[expose] public section

set_option linter.all false

/-!
# The global level bound for a system of deep subgroups

At each prime `v` of a finite set `S` there are normal subgroups `dp v ≤ sh v ≤ congAt v 1`,
and `dp v` is cut out inside `sh v` by a congruence condition. Given a saving on the top
layer `G / sh v` at the good primes, the number of fixed cosets of any `H` containing all
`dp v` is bounded by a power `< 1` of `[G : H]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LevelTheory

open Matrix Finset Real IsDedekindDomain NumberField Place

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {G : Type*} [Group G]

/-- A system of deep subgroups. -/
structure LvlSys (Y : LatRep K n G) where
  S : Finset (Prime' K)
  N : Prime' K → ℕ
  sh : Prime' K → Subgroup G
  dp : Prime' K → Subgroup G
  [shN : ∀ v, (sh v).Normal]
  [dpN : ∀ v, (dp v).Normal]
  fin : ∀ v, (dp v).index ≠ 0
  sh_le : ∀ v ∈ S, sh v ≤ Y.congAt v 1
  dp_le : ∀ v ∈ S, dp v ≤ sh v
  deep : ∀ v ∈ S, sh v ⊓ Y.congAt v (N v) ≤ dp v

attribute [instance] LvlSys.shN LvlSys.dpN

theorem log_relIndex_le {A B W : Subgroup G} (h : A ≤ B) (h0 : A.relIndex W ≠ 0) :
    log (B.relIndex W) ≤ log (A.relIndex W) :=
  log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h' =>
    h0 (Subgroup.relIndex_eq_zero_of_le_left h h')))
    (Nat.cast_le.2 (Subgroup.relIndex_le_of_le_left h h0))

namespace LvlSys

variable {Y : LatRep K n G} (Z : LvlSys Y) {ι : Type*} [Fintype ι]

/-- The group cut out by the deep conditions at the primes of `l`. -/
abbrev W (l : List (Prime' K)) : Subgroup G := meet Z.dp l

/-- The hypothesis on the top layers at the good primes. -/
def Top (t : ι → G) (par : TopPar) (good : Prime' K → Prop) : Prop :=
  ∀ v ∈ Z.S, good v → ∀ l : List (Prime' K), v ∉ l → ∀ H : Subgroup G, Stable (gen t) H →
    Z.W l ⊓ Z.sh v ≤ H → H ≤ Z.W l →
    TopB (Z.W l) H (gen t) (1 - par.α) par.κ (par.β * logq v)

/-- The trivial cost of the top layer. -/
def triv (v : Prime' K) : ℝ := (n * n : ℕ) * logq v + log ((Z.sh v).relIndex (Y.congAt v 1))

theorem triv_nonneg (v : Prime' K) : 0 ≤ Z.triv v :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (logq_nonneg v)) (log_natCast_nonneg _)

theorem index_sh {v : Prime' K} (hv : v ∈ Z.S) : (Z.sh v).index ≠ 0 := fun h =>
  Z.fin v (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le (Z.dp_le v hv)))

theorem log_le_triv {v : Prime' K} (hv : v ∈ Z.S) {W H : Subgroup G} (h : W ⊓ Z.sh v ≤ H) :
    log (H.relIndex W) ≤ Z.triv v := by
  have h1 := relIndex_cong (P := ofPrime v) (ρ := Y.ρv v) (U := ⊤)
    (hU := fun g _ => Y.int v g) 0
  rw [cong_zero, Subgroup.relIndex_top_right] at h1
  have h2 : (W ⊓ Z.sh v).relIndex W ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact relIndex_ne_zero_of_le (C := ⊤) (by simpa using Z.index_sh hv) le_top
  have e := Subgroup.relIndex_mul_index (Z.sh_le v hv)
  refine (log_relIndex_le h h2).trans ?_
  have h3 : log ((W ⊓ Z.sh v).relIndex W) ≤ log (Z.sh v).index := by
    refine log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h2)) (Nat.cast_le.2 ?_)
    rw [Subgroup.inf_relIndex_left, ← Subgroup.relIndex_top_right (H := Z.sh v)]
    exact Subgroup.relIndex_le_of_le_right le_top (by simpa using Z.index_sh hv)
  refine h3.trans ?_
  have h0 := e ▸ Z.index_sh hv
  rw [← e, Nat.cast_mul, log_mul (by exact_mod_cast left_ne_zero_of_mul h0)
    (by exact_mod_cast right_ne_zero_of_mul h0), triv, add_comm, logq, ← log_pow]
  gcongr
  · exact Nat.cast_pos.2 (Nat.pos_of_ne_zero h1.1)
  · exact_mod_cast h1.2

open scoped Classical in
/-- The cost of the piece at `v`. -/
def cost (par : TopPar) (a : 𝓞 K) (good : Prime' K → Prop) (v : Prime' K) (J : ℕ) : ℝ :=
  (if good v then (if par.β * logq v ≤ log J then par.κ else 0) else Z.triv v) +
    deepExp n (ordv v a) * logq v

theorem relIndex_ne {v : Prime' K} {W H : Subgroup G} (h : W ⊓ Z.dp v ≤ H) :
    H.relIndex W ≠ 0 := fun h0 => relIndex_ne_zero_of_le (C := ⊤) (B := W)
      (by simpa using Z.fin v) le_top (by
        rw [← Subgroup.inf_relIndex_left W]; exact Subgroup.relIndex_eq_zero_of_le_left h h0)

theorem fixB_at (t : ι → G) {a : 𝓞 K} (ha : a ≠ 0) (hat : (a : K) = lapDet Y.ρ t)
    {par : TopPar} {good : Prime' K → Prop} (htop : Z.Top t par good) {v : Prime' K}
    (hv : v ∈ Z.S) (l : List (Prime' K)) (hl : v ∉ l) (H : Subgroup G) (hS : Stable (gen t) H)
    (hN : Z.W l ⊓ Z.dp v ≤ H) (hH : H ≤ Z.W l) :
    FixB (Z.W l) H (gen t)
      (Z.cost par a good v (H.relIndex (Z.W l)) + (1 - par.α) * log (H.relIndex (Z.W l))) := by
  classical
  have hW : Stable (gen t) (Z.W l) := stable_meet _ _
  have h0 : lapDet (Y.ρv v) t ≠ 0 := by rw [LatRep.lapDet_ρv, ← hat]; simpa using ha
  have hc : (ofPrime v).Ds (-(ordv v a : ℤ)) (lapDet (Y.ρv v) t)⁻¹ := by
    rw [LatRep.lapDet_ρv, ← hat]; exact ds_inv_ordv v ha
  have hθ : 0 ≤ 1 - par.α := sub_nonneg.2 par.α_le
  have hst : Stable (gen t) (Z.W l ⊓ Z.sh v) := hW.inf (stable_of_normal _ _)
  have hle : Z.W l ⊓ Z.sh v ≤ (Z.W l ⊓ Z.sh v) ⊔ H ⊓ Z.W l := le_sup_left
  have hJ := Z.relIndex_ne hN
  have hJ' : (H ⊓ Z.W l).relIndex (Z.W l) ≠ 0 := by rwa [Subgroup.inf_relIndex_right]
  have hle' : H ⊓ Z.W l ≤ (Z.W l ⊓ Z.sh v) ⊔ H ⊓ Z.W l := le_sup_right
  unfold cost
  refine FixB.split hS hW inf_le_left ((stable_of_le le_rfl).inf (stable_of_normal _ _)) hst
    hJ ?_ fun x hx => ?_
  · have hT := fun hg => htop v hv hg l hl _ (hst.sup (hS.inf hW)) hle
      (sup_le inf_le_left inf_le_right)
    split_ifs with hg hsl
    · exact (hT hg).fixB par.κ_nonneg
    · rw [zero_add]
      refine (hT hg).resolve_right fun h => hsl (h.1.trans ?_)
      have := log_relIndex_le hle' hJ'
      rwa [Subgroup.inf_relIndex_right] at this
    · refine (fixB_log fun h => hJ' (Subgroup.relIndex_eq_zero_of_le_left hle' h)).mono ?_
      have := mul_nonneg hθ (log_relIndex_nonneg ((Z.W l ⊓ Z.sh v) ⊔ H ⊓ Z.W l) (Z.W l))
      linarith [Z.log_le_triv hv hle]
  · have hle2 : (Z.W l ⊓ Z.sh v) ⊓ Y.congAt v (Z.N v) ≤ H := fun y hy =>
      hN ⟨hy.1.1, Z.deep v hv ⟨hy.1.2, hy.2⟩⟩
    have hN' : (Z.W l ⊓ Z.sh v) ⊓ Y.congAt v (Z.N v) ≤ conjS x H ⊓ (Z.W l ⊓ Z.sh v) :=
      le_inf (le_conjS (W := Z.W l) (((stable_of_le le_rfl).inf (stable_of_normal _ _)).inf
        (stable_of_normal _ _)) hle2 hx.1) inf_le_left
    have := fixB_deep (hρ := Y.int v) (Y.detv v) h0 hc hst ((stable_conjS hS hx).inf hst)
      inf_le_right hN'
    rw [inf_eq_left.2 (inf_le_right.trans (Z.sh_le v hv) : Z.W l ⊓ Z.sh v ≤
      cg (ofPrime v) (Y.ρv v) (Y.int v) 1)] at this
    replace this := this.of_inf hst
    refine this.mono ?_
    have := mul_nonneg hθ (log_relIndex_nonneg H (Z.W l ⊓ Z.sh v))
    unfold logq; rw [ofPrime_q]; linarith

open scoped Classical in
/-- The trivial cost of the primes that are not good. -/
def exempt (good : Prime' K → Prop) : ℝ := ∑ v ∈ Z.S.filter (¬ good ·), Z.triv v

open scoped Classical in
/-- **The global bound.** -/
theorem exists_fixB (t : ι → G) {a : 𝓞 K} (ha : a ≠ 0) (hat : (a : K) = lapDet Y.ρ t)
    {par : TopPar} {good : Prime' K → Prop} (htop : Z.Top t par good)
    {H : Subgroup G} (hH : ∀ g, (∀ v ∈ Z.S, g ∈ Z.dp v) → g ∈ H) (ht : ∀ i, t i ∈ H) :
    ∃ s : Finset (Prime' K), ∑ v ∈ s, par.β * logq v ≤ log H.index ∧
      FixB ⊤ H (gen t) (2 * (n * n : ℕ) * logN a + Z.exempt good +
        par.κ * s.card + (1 - par.α) * log H.index) := by
  have hmeet : meet Z.dp [] ⊓ meet Z.dp Z.S.toList ≤ H := fun g hg =>
    hH g fun v hv => mem_meet.1 hg.2 v (mem_toList.2 hv)
  have h0 : H.relIndex (meet Z.dp []) ≠ 0 := fun h =>
    relIndex_meet_ne_zero Z.fin Z.S.toList _ (Subgroup.relIndex_eq_zero_of_le_left
      ((le_inf le_top le_rfl).trans hmeet) h)
  have hS : Stable (gen t) H := stable_of_le ((Subgroup.closure_le H).2
    (Set.range_subset_iff.2 ht))
  have hmain := fixB_chainIdx Z.fin (Z.cost par a good) (1 - par.α) Z.S.toList Z.S.nodup_toList
    (fun v hv l hl H hS hN hH => Z.fixB_at t ha hat htop (mem_toList.1 hv) l hl H hS hN hH)
    [] (by simp) H hS hmeet
  have hprod := prod_chainIdx Z.S.toList [] h0 hmeet
  have hfst := map_fst_chainIdx (K := Z.dp) (H := H) Z.S.toList []
  rw [meet_nil, Subgroup.relIndex_top_right] at hmain hprod h0
  set l := chainIdx Z.dp H [] Z.S.toList
  have hnd : (l.map Prod.fst).Nodup := hfst ▸ Z.S.nodup_toList
  have hsum : ∀ f : Prime' K → ℝ, (l.map fun p => f p.1).sum = ∑ v ∈ Z.S, f v := fun f => by
    rw [← sum_map_toList, ← hfst, List.map_map]; rfl
  have hlog : log H.index = (l.map fun p => log p.2).sum := by
    rw [← hprod, log_prod_eq l (hprod ▸ h0)]
  let sl : Prime' K × ℕ → Prop := fun p => par.β * logq p.1 ≤ log p.2
  refine ⟨((l.filter fun p => sl p).map Prod.fst).toFinset, ?_, hmain.mono ?_⟩
  · rw [hlog, List.sum_toFinset _ (hnd.sublist (List.filter_sublist.map _)), List.map_map]
    exact sum_filter_le l (fun p => par.β * logq p.1) (fun p => log p.2) fun _ =>
      log_natCast_nonneg _
  have h3 := sum_le_three l (fun p => Z.cost par a good p.1 p.2)
    (fun p => 2 * (n * n : ℕ) * ((ordv p.1 a : ℝ) * logq p.1))
    (fun p => if ¬ good p.1 then Z.triv p.1 else 0)
    (fun p => if sl p then par.κ else 0) fun p _ => by
      have hd : (deepExp n (ordv p.1 a) : ℝ) * logq p.1 =
          2 * (n * n : ℕ) * ((ordv p.1 a : ℝ) * logq p.1) := by unfold deepExp; push_cast; ring
      simp only [cost, hd, sl]
      split_ifs <;> linarith [par.κ_nonneg]
  rw [hsum fun v => 2 * (n * n : ℕ) * ((ordv v a : ℝ) * logq v),
    hsum fun v => if ¬ good v then Z.triv v else 0, ← mul_sum, sum_ite_const] at h3
  rw [List.toFinset_card_of_nodup (hnd.sublist (List.filter_sublist.map _)), List.length_map,
    exempt, sum_filter]
  have h4 := mul_le_mul_of_nonneg_left (sum_ordv_le ha Z.S)
    (by positivity : (0 : ℝ) ≤ 2 * (n * n : ℕ))
  linarith

end LvlSys

open scoped Classical in
/-- **The global bound** with the slack absorbed. -/
theorem LvlSys.exists_level_le (par : TopPar) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (G : Type) [Group G] (Y : LatRep K n G)
      (Z : LvlSys Y) (ι : Type) [Fintype ι] (t : ι → G) (a : 𝓞 K), a ≠ 0 →
      (a : K) = lapDet Y.ρ t → ∀ good : Prime' K → Prop, Z.Top t par good →
      ∀ H : Subgroup G, (∀ g, (∀ v ∈ Z.S, g ∈ Z.dp v) → g ∈ H) → (∀ i, t i ∈ H) →
      FixB ⊤ H (gen t) (B * Module.finrank ℚ K + 2 * (n * n : ℕ) * logN a +
        Z.exempt good + (1 - par.α / 2) * log H.index) := by
  obtain ⟨B, hB, h⟩ := exists_slack_le par
  refine ⟨B, hB, fun K _ _ n G _ Y Z ι _ t a ha hat good htop H hH ht => ?_⟩
  obtain ⟨s, hs, hf⟩ := Z.exists_fixB t ha hat htop hH ht
  exact hf.mono (by linarith [h K s _ hs])

end

end LevelTheory
