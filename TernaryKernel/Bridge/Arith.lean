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

public import TernaryKernel.Bridge.Lat

/-!
# The stabilizer of a lattice is commensurable with the standard congruence group
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.Br

open TernaryKernel NumberField Abs
open CoreLib (QA cjQ mapQ gram SUq Setup OrderApi)
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [NumberField K] {L : Submodule (𝓞 K) (Fin 3 → K)}
  {S : Finset Place}

/-! ## Localized lattices -/

theorem inLS_of_mem {x : Fin 3 → K} (hx : x ∈ L) : InLS L S x :=
  ⟨1, suppIn_one S, by rwa [Nat.cast_one, one_smul]⟩

theorem nsmul_mem_of_dvd {m n : ℕ} {x : Fin 3 → K} (h : m ∣ n) (hx : m • x ∈ L) : n • x ∈ L := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, mul_smul]; exact nsmul_mem hx k

theorem inLS_iff {x : Fin 3 → K} : InLS L S x ↔ ∃ m, SuppIn S m ∧ m • x ∈ L := by
  simp only [InLS, natCast_zsmul]

variable (L S) in
/-- `L_S` as an additive group. -/
def LS : AddSubgroup (Fin 3 → K) where
  carrier := {x | InLS L S x}
  add_mem' {x y} hx hy := by
    obtain ⟨m, hm, hx⟩ := inLS_iff.1 hx
    obtain ⟨n, hn, hy⟩ := inLS_iff.1 hy
    refine inLS_iff.2 ⟨m * n, suppIn_mul hm hn, ?_⟩
    rw [smul_add]
    exact add_mem (nsmul_mem_of_dvd (dvd_mul_right m n) hx)
      (nsmul_mem_of_dvd (dvd_mul_left n m) hy)
  zero_mem' := inLS_of_mem L.zero_mem
  neg_mem' {x} hx := by
    obtain ⟨m, hm, hx⟩ := inLS_iff.1 hx
    exact inLS_iff.2 ⟨m, hm, by rw [smul_neg]; exact neg_mem hx⟩

theorem mem_LS {x : Fin 3 → K} : x ∈ LS L S ↔ InLS L S x := Iff.rfl

theorem LS_of_suppIn {m : ℕ} (hm : SuppIn S m) {x : Fin 3 → K} (h : m • x ∈ LS L S) :
    x ∈ LS L S := by
  obtain ⟨n, hn, hx⟩ := inLS_iff.1 h
  exact inLS_iff.2 ⟨n * m, suppIn_mul hn hm, by rwa [mul_smul]⟩

theorem exists_nsmul_mem (hL : IsLattice L) (x : Fin 3 → K) : ∃ m, m ≠ 0 ∧ m • x ∈ L := by
  have hx : x ∈ Submodule.span K (L : Set (Fin 3 → K)) := by rw [hL.span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rwa [one_smul]⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, hx⟩ := hx
    obtain ⟨n, hn, hy⟩ := hy
    exact ⟨m * n, mul_ne_zero hm hn, by
      rw [smul_add]
      exact add_mem (nsmul_mem_of_dvd (dvd_mul_right m n) hx)
        (nsmul_mem_of_dvd (dvd_mul_left n m) hy)⟩
  | smul a x _ hx =>
    obtain ⟨m, hm, hx⟩ := hx
    have hal : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic a)
    obtain ⟨k, o, hk, ho⟩ := hal.exists_nsmul_eq (𝓞 K)
    refine ⟨k * m, mul_ne_zero hk hm, ?_⟩
    have := L.smul_mem o hx
    rw [mul_smul, smul_comm m a, ← smul_assoc, ho, algebraMap_smul]
    exact this

/-! ## Commensurability of the lattices -/

variable {σ : K ≃ₐ[ℚ] K} {J : Mat K} {p : Place}

/-- A common denominator comparing `L` with the standard lattice. -/
structure Den (M : Model σ J p) (L : Submodule (𝓞 K) (Fin 3 → K)) where
  d : ℕ
  hd : d ≠ 0
  up : ∀ x ∈ L, d • M.c.cv x ∈ std M.Z ∅
  down : ∀ i, d • M.c.cv.symm (gen M.Z i) ∈ L

theorem nonempty_den (M : Model σ J p) (hL : IsLattice L) : Nonempty (Den M L) := by
  obtain ⟨s, hs⟩ := (Submodule.FG.restrictScalars (R := ℤ) hL.fg)
  obtain ⟨a, ha, hA⟩ := exists_common_mul (ι := s) (fun x => up_mem (std M.Z ∅) (M.c.cv x))
    fun x => exists_std _
  obtain ⟨b, hb, hB⟩ := exists_common_mul (ι := Fin 3 × Bool)
    (fun i => up_mem L (M.c.cv.symm (gen M.Z i))) fun i => exists_nsmul_mem hL _
  refine ⟨⟨a * b, mul_ne_zero ha hb, fun x hx => ?_, fun i => ?_⟩⟩
  · have hx' : x ∈ Submodule.span ℤ (s : Set (Fin 3 → K)) := by rw [hs]; exact hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx => exact up_mem _ _ a b (hA ⟨x, hx⟩)
    | zero => rw [map_zero, smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, smul_add]; exact add_mem hx hy
    | smul z x _ hx => rw [map_zsmul, smul_comm]; exact zsmul_mem hx z
  · rw [mul_comm]; exact up_mem _ _ b a (hB i)

theorem std_mono {Z : Setup} {y : Fin 3 → Z.K} (h : y ∈ std Z ∅) : y ∈ std Z S := fun i =>
  ⟨fun v _ => (h i).1 v (Finset.notMem_empty v), fun v _ => (h i).2 v (Finset.notMem_empty v)⟩

theorem map_dv' {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (f : X ≃+ Y) (n : ℕ) (x : X) : f (dv n x) = dv n (f x) := map_dv f.toAddMonoidHom n x

namespace Den

variable {M : Model σ J p} (D : Den M L)

theorem upS {x : Fin 3 → K} (hx : x ∈ LS L S) : D.d • M.c.cv x ∈ std M.Z S := by
  obtain ⟨m, hm, hx⟩ := inLS_iff.1 hx
  refine std_of_suppIn hm ?_
  rw [smul_comm, ← map_nsmul]; exact std_mono (D.up _ hx)

theorem downS {y : Fin 3 → M.Z.K} (hy : y ∈ std M.Z S) : D.d • M.c.cv.symm y ∈ LS L S := by
  let f : (Fin 3 → M.Z.K) →+ (Fin 3 → K) :=
    (nsmulAddMonoidHom D.d).comp M.c.cv.symm.toAddMonoidHom
  exact std_le ((LS L S).comap f) (fun i => inLS_of_mem (D.down i))
    (fun m hm y h => LS_of_suppIn hm (by rwa [AddSubgroup.mem_comap, map_nsmul] at h)) hy

/-- `d²`. -/
def N : ℕ := D.d * D.d

theorem hN : D.N ≠ 0 := mul_ne_zero D.hd D.hd

theorem mi_of_pres {A : Mat M.Z.K}
    (h : ∀ x ∈ LS L S, M.c.cv.symm (A *ᵥ M.c.cv x) ∈ LS L S) : MI S (D.N • A) :=
  mi_of_mulVec fun j => by
    have := D.upS (h _ (D.downS (single_mem_std j)))
    rw [map_nsmul, AddEquiv.apply_symm_apply, Matrix.mulVec_smul, ← mul_smul,
      AddEquiv.apply_symm_apply] at this
    rw [Matrix.smul_mulVec]; exact this

theorem pres_of_mi {A : Mat M.Z.K} (h : MI S (dv D.N A)) {x : Fin 3 → K} (hx : x ∈ LS L S) :
    M.c.cv.symm (A *ᵥ M.c.cv x) ∈ LS L S := by
  have := D.downS (h.mulVec (D.upS hx))
  rwa [dv_mulVec, Matrix.mulVec_smul, N, dv_mul, dv_nsmul D.hd, ← map_nsmul,
    nsmul_dv D.hd] at this

end Den

/-! ## Congruence groups -/

variable {Z : Setup} {hO : OrderApi Z}

theorem mem_gamW_iff (hp : Z.p ∈ S) (n : Lev) (g : Z.G) :
    g ∈ (sys Z hO).gamW S n ↔ MI S (dv n.1 (mm g - 1)) := by
  rw [mi_dv_iff n.2]
  refine forall₂_congr fun v hv => ?_
  have hv' : v ≠ Z.p := fun e => hv (e ▸ hp)
  rw [mem_sysK, Setup.InKn, inK_iff]
  change MQDp _ (Z.lval (Z.toLoc v g) - 1) ↔ _
  rw [lval_toLoc hv', Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]

theorem cv_sub_one (M : Model σ J p) (g : G σ J) (x : Fin 3 → K) :
    M.c.cv.symm ((mm (M.c.e g) - 1) *ᵥ M.c.cv x) = (mm g - 1) *ᵥ x := by
  rw [AddEquiv.symm_apply_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, map_sub, M.c.cv_mulVec]

/-- A finite labelling of integral matrices separating classes modulo `n`. -/
theorem exists_label (S : Finset Place) {n : ℕ} (hn : n ≠ 0) :
    ∃ (α : Type) (_ : Finite α) (f : Mat Z.K → α),
      ∀ A B, MI S A → MI S B → f A = f B → MI S (dv n (B - A)) := by
  classical
  let T := {v : placesOf n // v.1 ∉ S}
  let k : T → ℕ := fun v => n.factorization v.1.1.prime
  have : Finite ((v : T) → Fin 3 → Fin 3 → ZMod (v.1.1.prime ^ k v) × ZMod (v.1.1.prime ^ k v)) :=
    inferInstance
  refine ⟨(v : T) → Fin 3 → Fin 3 → ZMod (v.1.1.prime ^ k v) × ZMod (v.1.1.prime ^ k v),
    this, fun A v i j => (red v.1.1 (k v) (Z.loc v.1.1 (A i j)).re,
      red v.1.1 (k v) (Z.loc v.1.1 (A i j)).im), fun A B hA hB e => (mi_dv_iff hn _).2 ?_⟩
  intro v hv i j
  have hA' := (mi_iff A).1 hA v hv i j
  have hB' := (mi_iff B).1 hB v hv i j
  by_cases hd : v ∈ placesOf n
  · have e' := congrFun (congrFun (congrFun e ⟨⟨v, hd⟩, hv⟩) i) j
    simp only [Prod.mk.injEq] at e'
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub]
    exact ⟨(red_eq_iff (Dp.zero_iff.1 hB'.1) (Dp.zero_iff.1 hA'.1)).1 e'.1.symm,
      (red_eq_iff (Dp.zero_iff.1 hB'.2) (Dp.zero_iff.1 hA'.2)).1 e'.2.symm⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd (mt (mem_placesOf hn).2 hd)]
    exact (mi_iff _).1 (hB.sub hA) v hv i j

theorem finiteIndex_of_label {X α : Type} [Group X] [Finite α] (H : Subgroup X) (f : X → α)
    (h : ∀ g g', f g = f g' → g⁻¹ * g' ∈ H) : H.FiniteIndex := by
  have : Finite (X ⧸ H) := Finite.of_injective (fun q : X ⧸ H => f q.out) fun q r e => by
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq]; exact h _ _ e
  exact Subgroup.finiteIndex_of_finite_quotient

theorem mm_inv_mul' (M : Model σ J p) (g : G σ J) : mm (M.c.e g⁻¹) * mm (M.c.e g) = 1 := by
  rw [map_inv, mm_inv_mul]

namespace Den

variable {M : Model σ J p} (D : Den M L)

theorem pres_of_mi' {g : G σ J} (h : MI S (dv D.N (mm (M.c.e g) - 1))) {x : Fin 3 → K}
    (hx : x ∈ LS L S) : mm g *ᵥ x ∈ LS L S := by
  have := D.pres_of_mi h hx
  rw [cv_sub_one, Matrix.sub_mulVec, Matrix.one_mulVec] at this
  simpa using add_mem this hx

theorem mem_of_gamW {hO : OrderApi M.Z} (hp : M.Z.p ∈ S) {g : G σ J}
    (h : M.c.e g ∈ (sys M.Z hO).gamW S ⟨D.N, D.hN⟩) : g ∈ arith σ J L S := by
  have h' : M.c.e g⁻¹ ∈ (sys M.Z hO).gamW S ⟨D.N, D.hN⟩ := by
    rw [map_inv M.c.e]; exact Subgroup.inv_mem _ h
  have h1 := (mem_gamW_iff (hO := hO) hp ⟨D.N, D.hN⟩ _).1 h
  have h2 := (mem_gamW_iff (hO := hO) hp ⟨D.N, D.hN⟩ _).1 h'
  exact fun x hx => ⟨D.pres_of_mi' h1 hx, D.pres_of_mi' h2 hx⟩

theorem mi_of_mem {g : G σ J} (hg : g ∈ arith σ J L S) : MI S (D.N • mm (M.c.e g)) :=
  D.mi_of_pres fun x hx => by
    rw [← M.c.cv_mulVec, AddEquiv.symm_apply_apply]; exact (hg x hx).1

theorem mi_diff {g g' : G σ J} (hg : g ∈ arith σ J L S)
    (h : MI S (dv (D.N * (D.N * D.N)) (D.N • mm (M.c.e g') - D.N • mm (M.c.e g)))) :
    MI S (dv D.N (mm (M.c.e (g⁻¹ * g')) - 1)) := by
  rw [← smul_sub, dv_mul, dv_mul, dv_nsmul D.hN] at h
  have := (D.mi_of_mem (inv_mem hg)).mul h
  have e : (D.N • mm (M.c.e g⁻¹)) * dv D.N (dv D.N (mm (M.c.e g') - mm (M.c.e g))) =
      dv D.N (mm (M.c.e (g⁻¹ * g')) - 1) := by
    rw [Matrix.smul_mul, dv, dv, dv, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 D.hN),
      one_mul, Matrix.mul_sub, mm_inv_mul',
      ← mm_mul, ← map_mul]
  rwa [e] at this

/-- The comparison of `Γ_S` with the standard congruence group. -/
def cmp (hO : OrderApi M.Z) (hp : M.Z.p ∈ S) :
    Cmp (sys M.Z hO) (S : Set Place) (arith σ J L S) where
  e := M.c.e
  m₀ := ⟨D.N, D.hN⟩
  le _ h := D.mem_of_gamW hp h
  fin := by
    obtain ⟨α, _, f, hf⟩ := exists_label (Z := M.Z) S
      (mul_ne_zero D.hN (mul_ne_zero D.hN D.hN))
    refine finiteIndex_of_label _ (fun g : arith σ J L S => f (D.N • mm (M.c.e g)))
      fun g g' e => (mem_gamW_iff (hO := hO) hp ⟨D.N, D.hN⟩ _).2 ?_
    exact D.mi_diff g.2 (hf _ _ (D.mi_of_mem g.2) (D.mi_of_mem g'.2) e)

end Den

end

end LayerLib.Br
