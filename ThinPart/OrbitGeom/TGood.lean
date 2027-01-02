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

public import ThinPart.OrbitGeom.TDev
public import ThinPart.OrbitGeom.TEmb

@[expose] public section

set_option linter.all false

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option autoImplicit false
set_option linter.style.openClassical false

namespace OrbitGeom.Tor

open Module
open scoped Classical

noncomputable section

open AddSubgroup

variable {G D ι : Type} [Group G] [Fintype G] [AddCommGroup D] [Fintype ι]

/-- A representative of the right coset `H g`. -/
def rrep (H : Subgroup G) (g : G) : G := ((g⁻¹ : G) : G ⧸ H).out⁻¹

theorem rrep_mem (H : Subgroup G) (g : G) : g * (rrep H g)⁻¹ ∈ H := by
  simpa [rrep] using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((g⁻¹ : G) : G ⧸ H)).symm

theorem rrep_mul {H : Subgroup G} {h : G} (hh : h ∈ H) (g : G) : rrep H (h * g) = rrep H g := by
  simp only [rrep]; congr 2; rw [QuotientGroup.eq]; simpa using hh

/-- A projection onto the `H`-fixed functions. -/
def rproj (H : Subgroup G) : (ι → G → ℤ) →+ (ι → G → ℤ) where
  toFun x i g := x i (rrep H g)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rproj_mem (H : Subgroup G) (x : ι → G → ℤ) : rproj H x ∈ (fact G ι).fix H :=
  fun h hh => by ext i g; change x i (rrep H (h⁻¹ * g)) = _; rw [rrep_mul (inv_mem hh)]; rfl

theorem rproj_eq {H : Subgroup G} {x : ι → G → ℤ} (hx : x ∈ (fact G ι).fix H) : rproj H x = x := by
  ext i g
  have := congrFun (congrFun (hx _ (rrep_mem H g)) i) g
  rw [fact_app] at this
  rw [← this]; simp [rproj]

/-- Transitivity of norms. -/
theorem Act.nrm_trans (a : Act G D) {Q H : Subgroup G} (h : Q ≤ H) :
    ∃ t : D →+ D, (∀ x, a.nrm H x = t (a.nrm Q x)) ∧
      ∀ x ∈ a.fix H, t x = (Q.subgroupOf H).index • x := by
  let t : D →+ D := AddMonoidHom.mk' (fun x => ∑ c : H ⧸ Q.subgroupOf H, a c.out x)
    fun x y => by simp [Finset.sum_add_distrib]
  refine ⟨t, fun x => ?_, fun x hx => ?_⟩
  · change _ = ∑ c : H ⧸ Q.subgroupOf H, a c.out (a.nrm Q x)
    let e : (H ⧸ Q.subgroupOf H) × Q ≃ H := Equiv.ofBijective
      (fun c => c.1.out * ⟨c.2, h c.2.2⟩) (by
        rw [Nat.bijective_iff_injective_and_card]
        refine ⟨?_, ?_⟩
        · rintro ⟨c, q⟩ ⟨c', q'⟩ e
          have : c = c' := by
            rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
            have e' : c.out⁻¹ * c'.out = (⟨q, h q.2⟩ * (⟨q', h q'.2⟩ : H)⁻¹) := by
              dsimp only at e; rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
            rw [e']; exact mul_mem q.2 (inv_mem q'.2)
          subst this
          exact Prod.ext rfl (Subtype.ext (congrArg (fun z : H => (z : G)) (mul_left_cancel e)))
        · rw [Nat.card_prod, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
          exact (Q.subgroupOf H).index_mul_card)
    rw [a.nrm_app, ← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [a.nrm_app, map_sum]
    exact Finset.sum_congr rfl fun q _ => a.mul_app _ _ _
  · change ∑ c : H ⧸ Q.subgroupOf H, a c.out x = _
    rw [Finset.sum_congr rfl fun (c : H ⧸ Q.subgroupOf H) _ => hx _ c.out.2, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl

theorem IdxLe.iInf {κ : Type} (s : Finset κ) {T : κ → AddSubgroup D} {S : AddSubgroup D} {n : ℕ}
    (h : ∀ i ∈ s, IdxLe (T i) S n) : IdxLe (⨅ i ∈ s, T i) S (n ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => exact .of_le (by simp) le_rfl
  | insert i s hi ih =>
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, pow_succ']
    exact (h i (by simp)).inf (ih fun j hj => h j (by simp [hj]))

namespace Dev
variable (V : Dev G ι)

/-- The uniform bound. -/
def Bd : ℕ := V.bd (Fintype.card G)

theorem bd_le (H : Subgroup G) : V.bd (Nat.card H) ≤ V.Bd :=
  Nat.pow_le_pow_right (pow_pos V.γ_pos _) (Nat.pow_le_pow_right three_pos
    (Nat.card_eq_fintype_card (α := G) ▸ Subgroup.card_le_card_group H))

/-- `[B^H : N_H B]` is bounded for every subgroup `H`. -/
theorem bound_all (H : Subgroup G) :
    IdxLe (V.B.map ((fact G ι).nrm H)) (V.B ⊓ (fact G ι).fix H) (V.Bd ^ Fintype.card G) := by
  set a := fact G ι
  set N := V.B.map (a.nrm H)
  let s := (Nat.card H).primeFactors
  have key : ∀ q ∈ s, ∃ m : ℕ, ¬ q ∣ m ∧ IdxLe (N.comap (nsmulAddMonoidHom m))
      (V.B ⊓ a.fix H) V.Bd := fun q hq => by
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    obtain ⟨P⟩ : Nonempty (Sylow q H) := inferInstance
    let Q := P.toSubgroup.map H.subtype
    have hQ : Q ≤ H := Subgroup.map_subtype_le _
    have e : Q.subgroupOf H = P := Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
    obtain ⟨t, t1, t2⟩ := a.nrm_trans hQ
    refine ⟨P.index, P.not_dvd_index, ?_⟩
    have α := ((V.bound _ Q rfl (P.isPGroup.map _)).1.mono (V.bd_le Q)).down
      (inf_le_inf_left V.B (a.fix_anti hQ))
    refine IdxLe.of_map (AddMonoidHom.id _) α (fun x hx => hx) fun x hx ⟨y, hy, ey⟩ => ?_
    change P.index • x ∈ N
    refine ⟨y, hy, ?_⟩
    rw [t1, ey, ← e]; exact t2 x hx.2
  choose! m hm hI using key
  refine ((IdxLe.iInf s hI).up_inf fun x hx => ?_).mono (Nat.pow_le_pow_right (V.bd_pos _) ?_)
  · by_contra hn
    have h1 : Nat.card H • x ∈ N := ⟨x, hx.2.1, a.nrm_of_mem hx.2.2⟩
    set d := addOrderOf (QuotientAddGroup.mk x : _ ⧸ N)
    have hd : ∀ k : ℕ, k • x ∈ N ↔ d ∣ k := fun k => by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    have hd1 : d ≠ 1 := fun e => hn ((one_smul ℕ x) ▸ (hd 1).2 (e ▸ dvd_rfl))
    have hq : d.minFac ∈ s := Nat.mem_primeFactors.2 ⟨Nat.minFac_prime hd1,
      (Nat.minFac_dvd d).trans ((hd _).1 h1), Nat.card_pos.ne'⟩
    have : m d.minFac • x ∈ N := (mem_iInf.1 (mem_iInf.1 hx.1 _) hq : _)
    exact hm _ hq ((Nat.minFac_dvd d).trans ((hd _).1 this))
  · refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 (Fintype.card G)) id (fun q hq => ?_)
      fun _ _ _ _ => id).trans (by simp)
    have := Nat.le_of_mem_primeFactors hq
    have h2 := Subgroup.card_le_card_group H
    rw [Nat.card_eq_fintype_card (α := G)] at h2
    exact Finset.mem_Icc.2 ⟨(Nat.prime_of_mem_primeFactors hq).pos, this.trans h2⟩

/-- The embedding of `B`. -/
def emb : Emb ((fact G ι).sub V.B V.stab) ι := ⟨V.B.subtype, fun _ _ => rfl, Subtype.val_injective,
  by rw [range_subtype]; exact V.fin⟩

theorem tate0_le {p : ℕ} (hp : p.Prime) {H : Subgroup G} (hH : IsPGroup p H) :
    ((fact G ι).sub V.B V.stab).tate0 H p ≤ p ^ (4 * 3 ^ Fintype.card G * Nat.clog 2 V.γ) := by
  have := Fact.mk hp
  obtain ⟨α, β⟩ := V.bound _ H rfl hH
  set a := fact G ι
  set b := a.sub V.B V.stab
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have can : ∀ x y : ι → G → ℤ, p • x = p • y → x = y := fun x y e => by
    ext i g
    have := congrFun (congrFun e i) g
    simp only [Pi.smul_apply, nsmul_eq_mul] at this
    exact mul_left_cancel₀ hp0 this
  let f : (ι → G → ℤ) →+ (ι → G → ℤ) := AddMonoidHom.id _ - rproj H
  let F : (ι → G → ℤ) × (ι → G → ℤ) →+ (ι → G → ℤ) := AddMonoidHom.fst _ _
  let Q : (ι → G → ℤ) × (ι → G → ℤ) →+ (ι → G → ℤ) := AddMonoidHom.snd _ _
  let S : AddSubgroup ((ι → G → ℤ) × (ι → G → ℤ)) :=
    (f.comp F).eqLocus ((nsmulAddMonoidHom p).comp Q) ⊓ ((b.fixMod H p).map V.B.subtype).comap F
  have hS : ∀ z ∈ S, z.1 - rproj H z.1 = p • z.2 ∧ ∃ x ∈ b.fixMod H p, (x : ι → G → ℤ) = z.1 :=
    fun z hz => hz
  have hmul : ∀ x ∈ b.fixMod H p, ∀ g ∈ H, ∃ y ∈ V.B, p • y = a g x - x := fun x hx g hg => by
    obtain ⟨y, e⟩ := hx g hg
    exact ⟨y, y.2, congrArg Subtype.val e⟩
  have hQ : ∀ z ∈ S, Q z ∈ a.fixQ H V.B := fun z hz g hg => by
    obtain ⟨e, x, hx, ex⟩ := hS z hz
    obtain ⟨y, hy, ey⟩ := hmul x hx g hg
    rw [ex] at ey
    have : y = a g z.2 - z.2 := can _ _ (by
      rw [ey, smul_sub, ← map_nsmul, ← e, map_sub, rproj_mem H z.1 g hg]; abel)
    exact this ▸ hy
  let T := (b.nrm H).range ⊔ mulS p V.B
  let pB := V.B.map (nsmulAddMonoidHom p)
  have t1 : IdxLe (((V.B ⊓ a.fix H) ⊔ pB).comap F) S (V.bd (Nat.card H)) := by
    refine IdxLe.of_map Q (β.down (U := S.map Q) (map_le_iff_le_comap.2 hQ))
      (fun z hz => ⟨z, hz, rfl⟩) fun z hz e => ?_
    obtain ⟨e1, x, hx, ex⟩ := hS z hz
    obtain ⟨d, hd, y, hy, ey⟩ := mem_sup.1 e
    change d + y = z.2 at ey
    have e3 := congrArg (rproj H) e1
    rw [map_sub, rproj_eq (rproj_mem H _), sub_self, ← ey, map_nsmul, map_add, rproj_eq hd] at e3
    have e4 : d = -rproj H y := eq_neg_of_add_eq_zero_left (can _ _ (e3.symm.trans (smul_zero _).symm))
    have e5 : z.1 - p • y = rproj H z.1 + p • d := by
      rw [← ey, smul_add] at e1; rw [add_comm, ← sub_eq_iff_eq_add, sub_right_comm, e1]; abel
    refine mem_sup.2 ⟨z.1 - p • y, ⟨V.B.sub_mem (ex ▸ x.2) (V.B.nsmul_mem hy p), ?_⟩, _, ⟨y, hy, rfl⟩,
      sub_add_cancel _ _⟩
    rw [e5]; exact add_mem (rproj_mem H _) (nsmul_mem hd p)
  have t2 : IdxLe ((V.B.map (a.nrm H)) ⊔ pB) ((V.B ⊓ a.fix H) ⊔ pB) (V.bd (Nat.card H)) := by
    unfold IdxLe; rw [idx_sup_of_le' le_sup_right]; exact α.up le_sup_left
  have t3 := (t2.comap F).trans t1
  have t4 : IdxLe (T.map V.B.subtype) ((b.fixMod H p).map V.B.subtype)
      (V.bd (Nat.card H) * V.bd (Nat.card H)) := by
    refine IdxLe.of_surj F t3 ?_ fun z _ e => ?_
    · rintro _ ⟨x, hx, rfl⟩
      have : ∀ i g, ∃ c : ℤ, p • c = f x i g := fun i g => by
        obtain ⟨y, -, ey⟩ := hmul x hx _ (rrep_mem H g)
        refine ⟨-y i g, ?_⟩
        have := congrFun (congrFun ey i) g
        simp only [Pi.sub_apply, a, fact_app, mul_inv_rev, inv_inv, inv_mul_cancel_right] at this
        rw [smul_neg, neg_eq_iff_eq_neg]; exact this.trans (neg_sub _ _).symm
      choose c hc using this
      exact ⟨(x, c), ⟨funext fun i => funext fun g => (hc i g).symm, x, hx, rfl⟩, by simp [F]⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨y, hy, rfl⟩, e⟩ := mem_sup.1 e
      exact ⟨_, add_mem (mem_sup_left ⟨⟨u, hu⟩, rfl⟩) (mem_sup_right ⟨⟨y, hy⟩, rfl⟩),
        (congrArg (· + p • y) (nrm_sub a V.B V.stab H ⟨u, hu⟩)).trans e⟩
  unfold IdxLe at t4
  rw [relIndex_map_map_of_injective _ _ V.B.subtype_injective] at t4
  refine (t4.2.trans (Nat.mul_le_mul (V.bd_le H) (V.bd_le H))).trans ?_
  have : V.γ ≤ p ^ Nat.clog 2 V.γ :=
    (Nat.le_pow_clog one_lt_two _).trans (Nat.pow_le_pow_left hp.two_le _)
  rw [Bd, bd, ← pow_add, ← pow_mul, show 4 * 3 ^ Fintype.card G * Nat.clog 2 V.γ =
    Nat.clog 2 V.γ * (2 * (3 ^ Fintype.card G + 3 ^ Fintype.card G)) by ring, pow_mul p]
  exact Nat.pow_le_pow_left this _

/-- **Bounded cohomology.** -/
theorem good : Good ((fact G ι).sub V.B V.stab) (Fintype.card ι)
    (4 * 3 ^ Fintype.card G * Nat.clog 2 V.γ) where
  cls p _ := (cls_red_eq p _ (fact G ι) V.B.subtype (fun _ _ => rfl) Subtype.val_injective V.emb.fin).trans
    (cls_red_fact p ι)
  coh _ hp _ hH := V.tate0_le hp hH

end Dev

end

end OrbitGeom.Tor
