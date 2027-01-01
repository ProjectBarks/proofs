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

public import FunctionFieldKernel.TreeSystem.Place
public import FunctionFieldKernel.Inputs.CobDef
public import FunctionFieldKernel.Algebra.Split

/-! # The trees of a `Setup`

Splittings of `D` at `∞` and at the places of `S`, fixed points and displacements. -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace TreeSystem

open KernelCore KernelCore.Trees Inputs

noncomputable section

/-! ### Generalities -/

section Gen
variable {k : Type} [Field k] [FFld k] {a b : k}

theorem a_ne_of_aniso (h : Aniso a b) : a ≠ 0 := fun e =>
  one_ne_zero (congrArg (·.imI) (h ⟨0, 1, 0, 0⟩ (by simp [nrd, e])))

theorem b_ne_of_aniso (h : Aniso a b) : b ≠ 0 := fun e =>
  one_ne_zero (congrArg (·.imJ) (h ⟨0, 0, 1, 0⟩ (by simp [nrd, e])))

theorem inOS_of_mem {O : Submodule (OInt k) (Quat a b)} {W : Set (Place k)} {x : Quat a b}
    (hx : x ∈ O) : InOS O W x := ⟨1, supp_one, by rwa [one_smul]⟩

theorem inOS_add {O : Submodule (OInt k) (Quat a b)} {W : Set (Place k)} {x y : Quat a b}
    (hx : InOS O W x) (hy : InOS O W y) : InOS O W (x + y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [smul_add]
  exact add_mem (by rw [mul_comm, mul_smul]; exact O.smul_mem _ hx)
    (by rw [mul_smul]; exact O.smul_mem _ hy)

theorem inOS_neg {O : Submodule (OInt k) (Quat a b)} {W : Set (Place k)} {x : Quat a b}
    (hx : InOS O W x) : InOS O W (-x) :=
  let ⟨s, hs, h⟩ := hx; ⟨s, hs, by rw [smul_neg]; exact neg_mem h⟩

variable (W : Set (Place k)) in
/-- `O_W` as a subring. -/
def osRing {O : Submodule (OInt k) (Quat a b)} (hO : IsOrder O) : Subring (Quat a b) where
  carrier := {x | InOS O W x}
  mul_mem' hx hy := InOS.mul hO hx hy
  one_mem' := inOS_of_mem hO.one_mem
  add_mem' := inOS_add
  zero_mem' := inOS_of_mem O.zero_mem
  neg_mem' := inOS_neg

end Gen

section Split

variable {k K : Type} [Field k] [Field K] [_root_.Algebra k K] {a b : k}

/-- The splitting of `D` over `K` induced by an isomorphism `D_K ≃ M₂(K)`. -/
def rhoOf (e : Quat (algebraMap k K a) (algebraMap k K b) ≃ₐ[K] M2 K) : Quat a b →ₐ[k] M2 K where
  toRingHom := e.toRingEquiv.toRingHom.comp (qmap (algebraMap k K))
  commutes' c := by
    change e (qmap (algebraMap k K) (KernelCore.Algebra.sc c)) = _
    rw [KernelCore.Algebra.qmap_sc, KernelCore.Algebra.sc_eq, AlgEquiv.commutes]; rfl

theorem det_rhoOf [NeZero (2 : K)] (e : Quat (algebraMap k K a) (algebraMap k K b) ≃ₐ[K] M2 K)
    (x : Quat a b) : (rhoOf e x).det = algebraMap k K (nrd x) :=
  (KernelCore.Algebra.equiv_det e _).trans (nrd_qmap _ x)

theorem tr_rhoOf [NeZero (2 : K)] (e : Quat (algebraMap k K a) (algebraMap k K b) ≃ₐ[K] M2 K)
    (x : Quat a b) : tr (rhoOf e x) = algebraMap k K (trd x) :=
  (Matrix.trace_fin_two _).symm.trans
    ((KernelCore.Algebra.equiv_trace e _).trans (KernelCore.Algebra.trd_qmap _ x))

theorem nonempty_equiv [NeZero (2 : K)] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : ¬ Aniso a b) :
    Nonempty (Quat a b ≃ₐ[K] M2 K) := by
  refine (KernelCore.Algebra.splits_iff_equiv ha hb).1 ((KernelCore.Algebra.splits_iff_isotropic ha hb).2 ?_)
  unfold Aniso at h
  push Not at h
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, h2, h1⟩

end Split

/-! ### The local fields -/

/-- `k_∞` as a `k`-algebra. -/
@[reducible] def algInf (k : Type) [Field k] [FFld k] [RatF k] : _root_.Algebra k (Kinf k) :=
  (toInf k).toAlgebra

attribute [local instance] algInf

variable (Z : Setup)

/-- The completions at `∞` and at the places of `S`. -/
abbrev FZ : Z.Tv → Type
  | none => Kinf Z.k
  | some v => Kv v.1

instance fldZ : ∀ i, Field (FZ Z i)
  | none => inferInstanceAs (Field (Kinf Z.k))
  | some v => inferInstanceAs (Field (Kv v.1))

instance dvalZ : ∀ i, DVal (FZ Z i)
  | none => inferInstanceAs (DVal (Kinf Z.k))
  | some v => inferInstanceAs (DVal (Kv v.1))

instance algZ : ∀ i, _root_.Algebra Z.k (FZ Z i)
  | none => algInf Z.k
  | some v => inferInstanceAs (_root_.Algebra Z.k (Kv v.1))

theorem ordF_eq (i : Z.Tv) (c : Z.k) : ordF (FZ Z) i c = treeOrd Z i c := by
  cases i with
  | none => exact (congrArg Neg.neg (ex_toInf c)).trans (neg_neg _)
  | some v => exact congrArg Neg.neg (ex_embv v.1 c)

theorem qs_eq : qs (FZ Z) = treeQ Z := funext fun i => by
  cases i with
  | none => exact qres_inf
  | some v => exact qres_eq v.1

/-- `D` splits at `∞` and at the places of `S`. -/
class SplitZ : Prop where
  inf : ¬ Z.RamInf
  fin : ∀ v ∈ Z.S, ¬ Z.Ram v
  api : OrderApi Z

variable [SplitZ Z]

/-- The splitting at `∞`. -/
def splInf : Z.Dinf ≃ₐ[Kinf Z.k] M2 (Kinf Z.k) :=
  (nonempty_equiv ((map_ne_zero _).2 (a_ne_of_aniso Z.aniso))
    ((map_ne_zero _).2 (b_ne_of_aniso Z.aniso)) (SplitZ.inf (Z := Z))).some

/-- The matrix model at a place of `S`. -/
def mdl (v : {v // v ∈ Z.S}) : MatModel Z v.1 :=
  ((SplitZ.api (Z := Z)).model v.1 (SplitZ.fin v.1 v.2)).some

/-- `D → M₂(k_i)`. -/
def rho : ∀ i, Z.D →ₐ[Z.k] M2 (FZ Z i)
  | none => rhoOf (K := Kinf Z.k) (splInf Z)
  | some v => rhoOf (K := Kv v.1) (mdl Z v).φ

/-- The system of splittings of `Z`. -/
def sys : Sys Z.k Z.D (FZ Z) where
  ρ := rho Z
  nrd := nrd
  trd := trd
  det_ρ
    | none, x => det_rhoOf (K := Kinf Z.k) (splInf Z) x
    | some v, x => det_rhoOf (K := Kv v.1) (mdl Z v).φ x
  tr_ρ
    | none, x => tr_rhoOf (K := Kinf Z.k) (splInf Z) x
    | some v, x => tr_rhoOf (K := Kv v.1) (mdl Z v).φ x
  OS := osRing (Z.S : Set (Place Z.k)) Z.isOrder

theorem isSys : IsSys Z (sys Z) where
  nrd_eq _ := rfl
  trd_eq _ := rfl
  mem_OS _ := Iff.rfl
  ord_eq := ordF_eq Z
  q_eq i := congrFun (qs_eq Z) i

/-! ### Fixed points and displacements -/

variable {Z}

theorem mbd_iff_mem (v : {v // v ∈ Z.S}) (x : Z.D) :
    MBd 0 ((sys Z).ρ (some v) x) ↔ Z.loc v.1 x ∈ Z.Ocomp v.1 :=
  ((mdl Z v).mem _).symm

theorem mem_of_inOS {x : Z.D} (h : InOS Z.O ∅ x) : x ∈ Z.O := by
  obtain ⟨s, ⟨hs, hW⟩, hx⟩ := h
  have hu : IsUnit s := by
    by_contra hu
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {s})
      (fun e => hu (Ideal.span_singleton_eq_top.1 e))
    have hm : s ∈ M := hle (Ideal.mem_span_singleton_self s)
    exact hW ⟨M, hM.isPrime, fun e => hs (by rw [e] at hm; exact hm)⟩ hm
  obtain ⟨u, rfl⟩ := hu
  simpa using Z.O.smul_mem (↑u⁻¹ : OInt Z.k) hx

theorem inOS_empty_of_mem {x : Z.D} (h : x ∈ Z.O) : InOS Z.O ∅ x := inOS_of_mem h

theorem mbd_of_mem {x : Z.D} (h : x ∈ Z.O) (v : {v // v ∈ Z.S}) :
    MBd 0 ((sys Z).ρ (some v) x) :=
  (mbd_iff_mem v x).2 (((SplitZ.api (Z := Z)).inOS_iff ∅ x).1 (inOS_empty_of_mem h) v.1
    (Set.notMem_empty _))

/-- An element of `Γ` fixing the components of `o` at the places of `S` lies in `O`. -/
theorem mem_of_fix (g : Z.Gamma)
    (h : ∀ v, dst (o (FZ Z) (some v)) ((sys Z).mv (gamU Z g) (o (FZ Z)) (some v)) = 0) :
    (g : Z.G).val ∈ Z.O := by
  refine mem_of_inOS (((SplitZ.api (Z := Z)).inOS_iff ∅ _).2 fun v _ => ?_)
  by_cases hv : v ∈ Z.S
  · refine (mbd_iff_mem ⟨v, hv⟩ _).1 (near_root.1 ?_)
    exact (smul_eq_iff_pres ((sys Z).dex_act_of_one (g := gamU Z g) (g : Z.G).norm_eq (some ⟨v, hv⟩))
      _).1 (dst_eq_zero.1 (h ⟨v, hv⟩)).symm
  · exact ((SplitZ.api (Z := Z)).inOS_iff _ _).1 g.2.1 v hv

/-- The displacement at a place of `S`. -/
theorem dst_disp (g : Z.Gamma) (v : {v // v ∈ Z.S}) (x : Tr (FZ Z)) (s : Z.k) (a : ℕ)
    (hx : dst (o (FZ Z) (some v)) (x (some v)) = 0) (hs : s ≠ 0)
    (hO : s • (g : Z.G).val ∈ Z.O) (ha : ordv v.1 s ≤ a) (ht : (g : Z.G).tr ≠ 0)
    (hta : ordv v.1 (g : Z.G).tr ≤ -a) :
    dst (x (some v)) ((sys Z).mv (gamU Z g) x (some v)) = 2 * a := by
  have hn : (sys Z).nrd (gamU Z g) = 1 := (g : Z.G).norm_eq
  have hord : ∀ c, ordF (FZ Z) (some v) c = ordv v.1 c := ordF_eq Z (some v)
  refine le_antisymm ?_ (Sys.le_dst_mv_of_trd hn x (some v) ht (by rw [hord]; exact hta))
  rw [Sys.mv_apply, ← dst_eq_zero.1 hx, dst_le_iff_near ((sys Z).dex_act_of_one hn _)]
  have h1 := mbd_of_mem hO v
  rw [Sys.ρ_smul, ← add_neg_cancel (ex (algebraMap Z.k (FZ Z (some v)) s)),
    mbd_smul (alg_ne (F := FZ Z) (some v) hs), ex_alg, neg_neg, hord] at h1
  exact near_root.2 (h1.mono ha)

end

end TreeSystem
