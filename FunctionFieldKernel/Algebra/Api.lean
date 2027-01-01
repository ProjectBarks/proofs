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

public import FunctionFieldKernel.Algebra.Index
public import FunctionFieldKernel.Iface.Local
public import FunctionFieldKernel.Iface.Density

/-!
# The order theory on `Alg` and `Setup`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField Submodule

section Generic
variable {F : Type} [Field F] {a b : F}

theorem aniso_left (h : Aniso a b) : a ≠ 0 := fun e =>
  one_ne_zero (congrArg (·.imI) (h ⟨0, 1, 0, 0⟩ (by simp [nrd, e])))

theorem aniso_right (h : Aniso a b) : b ≠ 0 := fun e =>
  one_ne_zero (congrArg (·.imJ) (h ⟨0, 0, 1, 0⟩ (by simp [nrd, e])))

theorem aniso_iff [NeZero (2 : F)] (ha : a ≠ 0) (hb : b ≠ 0) : Aniso a b ↔ ¬ Splits a b := by
  rw [splits_iff_isotropic ha hb]
  exact ⟨fun h ⟨x, hx, e⟩ => hx (h x e), fun h x e => by_contra fun hx => h ⟨x, hx, e⟩⟩

end Generic

/-! ### `Alg` -/

variable {Fc : Type} [Field Fc] [FFld Fc]

theorem ram_iff (A : Alg) (v : Place A.k) : A.Ram v ↔ Ram A.a A.b v :=
  aniso_iff (emb_ne_zero v (aniso_left A.aniso)) (emb_ne_zero v (aniso_right A.aniso))

theorem finiteRam (A : Alg) : FiniteRam A :=
  (finite_ram (aniso_left A.aniso) (aniso_right A.aniso)).subset fun v => (ram_iff A v).1

theorem existsMaxOrder (A : Alg) : ExistsMaxOrder A :=
  exists_gmaxOrder (aniso_left A.aniso) (aniso_right A.aniso)

/-- `G_v ≅ SL₂(k_v)` at every split place. -/
theorem nonempty_slEquiv (A : Alg) {v : Place A.k} (hv : ¬ A.Ram v) :
    Nonempty (A.Gv v ≃* SL2v v) :=
  let ⟨e⟩ := (splits_iff_equiv (emb_ne_zero v (aniso_left A.aniso))
    (emb_ne_zero v (aniso_right A.aniso))).1 (not_not.1 (mt (ram_iff A v).2 hv))
  ⟨slEquiv e⟩

/-! ### Valuations -/

section Val
variable {v : FP Fc}

theorem vdeep_zero {x : Kv v} : VDeep v 0 x ↔ ‖x‖ ≤ 1 := by
  rw [VDeep, neg_zero, WithZero.exp_zero, nle_one_iff]

theorem vdeep_nat {n : ℕ} {x : Kv v} : VDeep v n x ↔ ‖x‖ ≤ ‖pi v ^ n‖ := by
  rw [norm_pow, norm_le_pi_pow_iff]; rfl

theorem isIntegral_of_inR {c : Fc} (h : InR (OInt Fc) c) :
    IsIntegral (OInt Fc) c :=
  let ⟨_, hr⟩ := h; hr ▸ isIntegral_algebraMap

/-- `(2 : F[T])` is a unit. -/
theorem two_notMem (v : FP Fc) : (2 : OInt Fc) ∉ v.asIdeal := fun h => by
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h two_unit_OInt)

/-- A place outside any finite set. -/
theorem exists_odd_notMem (T : Finset (FP Fc)) :
    ∃ v : FP Fc, v ∉ T ∧ (2 : OInt Fc) ∉ v.asIdeal := by
  let φ := algebraMap (Polynomial (Fq Fc)) (OInt Fc)
  have hex : ∀ w : FP Fc, ∃ g : Polynomial (Fq Fc), g ≠ 0 ∧ φ g ∈ w.asIdeal := fun w => by
    obtain ⟨g, hg, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Ideal.IsIntegral.under_ne_bot (Polynomial (Fq Fc)) w.ne_bot)
    exact ⟨g, h0, hg⟩
  choose g hg0 hg using hex
  set N : Polynomial (Fq Fc) := ∏ w ∈ T, g w with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hg0 w
  have hdeg : 0 < (Polynomial.X * N).natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hN0, Polynomial.natDegree_X]; omega
  have htop : Ideal.span {φ (Polynomial.X * N + 1)} ≠ ⊤ := fun e => by
    have : FaithfulSMul (Polynomial (Fq Fc)) (OInt Fc) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 OInt.injective_poly
    have hu := (isUnit_map_iff φ _).1 (Ideal.span_singleton_eq_top.1 e)
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [show (1 : Polynomial (Fq Fc)) = Polynomial.C 1 from rfl, Polynomial.natDegree_add_C] at this
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ htop
  let v : FP Fc := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM
    (OInt.not_isField Fc)⟩
  refine ⟨v, fun hv => hM.ne_top ((Ideal.eq_top_iff_one _).2 ?_), two_notMem v⟩
  have h1 : φ N ∈ M := M.mem_of_dvd (map_dvd φ (Finset.dvd_prod_of_mem g hv)) (hg v)
  have h2 := hle (mem_span_singleton_self _)
  rw [map_add, map_one, map_mul] at h2
  exact (M.add_mem_iff_right (M.mul_mem_left _ h1)).1 h2

/-- The element `-1` of `SL₁`. -/
def negOne {F : Type} [CommRing F] {a b : F} : SL1 a b := ⟨-1, by rw [nrd_neg, nrd_one]⟩

/-- `-1` lies outside every proper congruence subgroup at an odd place. -/
theorem exists_proper {a b : Fc} {O : GMod a b} (hO : KernelCore.IsOrder O) (T : Finset (FP Fc)) :
    ∃ l : Level (T : Set (FP Fc)), congW hO T l.1 ≠ ⊤ := by
  obtain ⟨v, hv, h2⟩ := exists_odd_notMem T
  have hO' := (isOrder_iff.1 hO).isOrder_comp v
  refine ⟨⟨v.asIdeal, v.ne_bot, fun w hw hle => hv ?_⟩, fun e => ?_⟩
  · rwa [HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)]
  let g : gammaW hO (T : Set (FP Fc)) := ⟨negOne, (mem_gammaW_iff hO).2
    ⟨1, supp_one, by rw [one_smul]; exact neg_mem hO.one_mem⟩⟩
  have hg : g ∈ congW hO _ v.asIdeal := e ▸ Subgroup.mem_top g
  obtain ⟨z, hz, ez⟩ := (mem_congW_iff hO v.ne_bot).1 hg v hv
  rw [expo_self, smulLin_apply, pow_one, sl1_val_map] at ez
  have h21 : ‖(2 : Kv v)‖ = 1 := by rw [← emb_two v]; exact norm_int_eq_one h2
  have e2 : nrd (pi v • z) = 2 ^ 2 := by
    rw [ez]; change nrd (qemb v (-1 : Q Fc a b) - 1) = _
    simp [nrd]; norm_num
  have hlt : ‖nrd (pi v • z)‖ < 1 := by
    rw [nrd_smul, norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hO'.integral hz).1).trans_lt
      (pow_lt_one₀ (norm_nonneg _) (norm_pi_lt v) two_ne_zero)
  rw [e2, norm_pow, h21, one_pow] at hlt
  exact lt_irrefl _ hlt

end Val

/-! ### `Setup` -/

variable (Z : Setup)

theorem ocomp_eq (v : Place Z.k) : Z.Ocomp v = comp v Z.O := rfl

theorem isOrder_setup : IsOrder Z.O := isOrder_iff.1 Z.isOrder

theorem isMaxOrder_ocomp (v : Place Z.k) : IsMaxOrder (Z.Ocomp v) :=
  (isMaxOrder_iff_comp (isOrder_setup Z)).1 (isMaxOrder_iff.1 Z.maxO) v

theorem inK_iff {v : Place Z.k} {n : ℕ} {g : Z.Gv v} :
    Z.InK v n g ↔ g.val - 1 ∈ deep n (Z.Ocomp v) := by
  rw [Setup.InK, maxIdeal_pow_smul]

/-- `K_v(n)` as a subgroup. -/
def kSub (v : Place Z.k) (n : ℕ) : Subgroup (Z.Gv v) := Kc (isMaxOrder_ocomp Z v).1 n

theorem mem_kSub {v : Place Z.k} {n : ℕ} {g : Z.Gv v} : g ∈ kSub Z v n ↔ Z.InK v n g :=
  (inK_iff Z).symm

/-- The matrix model at a split place. -/
def matModel {v : Place Z.k} (hv : ¬ Z.Ram v) : MatModel Z v :=
  have h := exists_equiv_matOrd (emb_ne_zero v (aniso_left Z.aniso))
    (emb_ne_zero v (aniso_right Z.aniso)) (not_not.1 (mt (ram_iff Z.toAlg v).2 hv))
    (isMaxOrder_ocomp Z v)
  let e := h.choose
  have he : Z.Ocomp v = matOrd e := Submodule.ext h.choose_spec
  { φ := e
    det := equiv_det e
    trace := equiv_trace e
    mem := fun x => (h.choose_spec x).trans (forall₂_congr fun _ _ => vdeep_zero.symm)
    e := slEquiv e
    e_eq := fun _ => rfl
    mem_K := fun n g => by
      rw [inK_iff, he, mem_scale_matOrd (pi_pow_ne v n)]
      refine forall₂_congr fun i j => ?_
      rw [vdeep_nat, map_sub, map_one]; rfl }

/-- The `k`-algebra map `D → M₂(k_v)` of a matrix model. -/
def rho {v : Place Z.k} (m : MatModel Z v) : Z.D →ₐ[Z.k] M2 (Kv v) where
  toRingHom := m.φ.toAlgHom.toRingHom.comp (Z.loc v)
  commutes' c := by
    change m.φ (qemb v (sc c)) = _
    rw [qmap_sc, sc_eq, AlgEquiv.commutes]; rfl

theorem rho_apply {v : Place Z.k} (m : MatModel Z v) (x : Z.D) :
    rho Z m x = m.φ (Z.loc v x) := rfl

theorem mem_ocomp_ram {v : Place Z.k} (hv : Z.Ram v) (x : Z.Dv v) :
    x ∈ Z.Ocomp v ↔ VDeep v 0 (nrd x) :=
  ((isMaxOrder_iff_ram (ha := emb_ne_zero v (aniso_left Z.aniso))
    (hb := emb_ne_zero v (aniso_right Z.aniso)) (h := (ram_iff Z.toAlg v).1 hv)).1
    (isMaxOrder_ocomp Z v) x).trans vdeep_zero.symm

theorem orderApi : OrderApi Z where
  finite_ram := finiteRam Z.toAlg
  model _ hv := ⟨matModel Z hv⟩
  ram_mem _ hv := mem_ocomp_ram Z hv
  star_mem _ hx := (isOrder_setup Z).gstar hx
  integral _ hx := ⟨isIntegral_of_inR ((isOrder_setup Z).gintegral hx).2,
    isIntegral_of_inR ((isOrder_setup Z).gintegral hx).1⟩
  inOS_iff _ _ := inOS_iff (isOrder_setup Z).toIsLat
  index_le l := index_congW Z.isOrder l
  proper := exists_proper Z.isOrder Z.S

end KernelCore.Algebra

end
