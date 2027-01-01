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

public import DegreeSixKernel.Imports
public import DegreeSixKernel.LayerExclusion.L.Ker
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Equivariant splittings of the central quotient -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

namespace LayerExclusion.L

noncomputable section
open DegreeSixKernel KernelCore Filter Topology

variable {Z : Setup}

/-- An open subgroup contains an open subgroup normalized by a given compact open subgroup. -/
theorem exists_core {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K U : Subgroup G} (hK : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (hU : IsOpen (U : Set G)) :
    ∃ O : Subgroup G, O ≤ U ∧ O ≤ K ∧ IsOpen (O : Set G) ∧
      ∀ k ∈ K, ∀ o ∈ O, k * o * k⁻¹ ∈ O := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hW : IsOpen ((U.subgroupOf K : Subgroup K) : Set K) := Subgroup.subgroupOf_isOpen K U hU
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨Subgroup.isClosed_of_isOpen _ hW, hW⟩ (one_mem (U.subgroupOf K))
  refine ⟨N.toSubgroup.map K.subtype, ?_, Subgroup.map_subtype_le _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hN hx
  · rw [Subgroup.coe_map]
    exact hKo.isOpenMap_subtype_val _ N.isOpen
  · rintro k hk _ ⟨x, hx, rfl⟩
    exact ⟨_, N.isNormal'.conj_mem x hx ⟨k, hk⟩, rfl⟩

namespace Ctx

variable (W : Ctx Z)

theorem exists_open_split : ∃ U : Subgroup W.X.E, IsOpen (U : Set W.X.E) ∧
    ∀ e ∈ U, e ∈ W.X.C → e ∈ W.X.C0 := by
  obtain ⟨c, hc, -, h⟩ := W.exists_gen
  by_cases h0 : c ∈ W.X.C0
  · exact ⟨⊤, isOpen_univ, fun e _ he => (h e he).elim id fun h' => by
      simpa using mul_mem h0 h'⟩
  · have hU : {e : W.X.E | c⁻¹ * e ∉ W.X.C0} ∈ 𝓝 (1 : W.X.E) :=
      (W.isClosed_C0.isOpen_compl.preimage (continuous_const_mul c⁻¹)).mem_nhds
        (by change c⁻¹ * 1 ∉ W.X.C0; rwa [mul_one, inv_mem_iff])
    obtain ⟨U, hUo, hsub⟩ := W.X.basisE _ hU
    exact ⟨U, hUo, fun e he hec => (h e hec).resolve_right (hsub he)⟩

/-- An equivariant splitting of `Ec → G(𝔸_f)` over `K(n)`. -/
structure Spl where
  /-- The image of the splitting, possibly over a larger group. -/
  O : Subgroup W.Ec
  isOpen : IsOpen (O : Set W.Ec)
  inj : ∀ z ∈ O, W.π z = 1 → z = 1
  conj : ∀ b, W.π b ∈ W.K1 → ∀ o ∈ O, b * o * b⁻¹ ∈ O
  n : Lev
  surj : ∀ x ∈ W.K n, ∃ o ∈ O, W.π o = x ∧ W.cEc o ∈ O

theorem nonempty_spl : Nonempty W.Spl := by
  obtain ⟨U, hU, hUC⟩ := W.exists_open_split
  obtain ⟨O, hOU, -, hO, hconj⟩ := exists_core W.isCompact_Δ W.isOpen_Δ hU
  obtain ⟨n, hn⟩ := W.exists_K_le_map (U := O ⊓ O.comap W.cE) (hO.inter (hO.preimage W.continuous_cE))
  refine ⟨⟨O.map W.qc, W.isOpenMap_qc _ hO, ?_, ?_, n, fun x hx => ?_⟩⟩
  · rintro _ ⟨e, he, rfl⟩ h
    exact W.qc_eq_one.2 (hUC e (hOU he) h)
  · rintro b hb _ ⟨e, he, rfl⟩
    obtain ⟨b, rfl⟩ := W.qc_surj b
    exact ⟨_, hconj b hb e he, by simp⟩
  · obtain ⟨e, he, rfl⟩ := hn hx
    exact ⟨W.qc e, ⟨e, he.1, rfl⟩, rfl, ⟨_, he.2, rfl⟩⟩

/-- A fixed splitting. -/
def spl : W.Spl := W.nonempty_spl.some

end Ctx

namespace Ctx.Spl

variable {W : Ctx Z} (P : W.Spl)

theorem ext {a b : W.Ec} (ha : a ∈ P.O) (hb : b ∈ P.O) (h : W.π a = W.π b) : a = b :=
  inv_mul_eq_one.1 (P.inj _ (mul_mem (inv_mem ha) hb) (by simp [h]))

/-- The splitting, as a total function. -/
def sg (x : W.X.A) : W.Ec := open Classical in
  if h : ∃ o ∈ P.O, W.π o = x then h.choose else W.cen2.lf x

theorem sg_eq {o : W.Ec} (ho : o ∈ P.O) : P.sg (W.π o) = o := by
  have h : ∃ o' ∈ P.O, W.π o' = W.π o := ⟨o, ho, rfl⟩
  rw [sg, dif_pos h]
  exact P.ext h.choose_spec.1 ho h.choose_spec.2

@[simp] theorem π_sg (x : W.X.A) : W.π (P.sg x) = x := by
  unfold sg
  split_ifs with h
  · exact h.choose_spec.2
  · exact W.cen2.π_lf x

theorem sg_mem {x : W.X.A} (hx : x ∈ W.K P.n) : P.sg x ∈ P.O := by
  obtain ⟨o, ho, rfl, -⟩ := P.surj x hx
  rwa [P.sg_eq ho]

theorem cEc_sg_mem {x : W.X.A} (hx : x ∈ W.K P.n) : W.cEc (P.sg x) ∈ P.O := by
  obtain ⟨o, ho, rfl, h⟩ := P.surj x hx
  rwa [P.sg_eq ho]

theorem cEc_sg {x : W.X.A} (hx : x ∈ W.K P.n) : W.cEc (P.sg x) = P.sg (W.cA x) := by
  have := P.sg_eq (P.cEc_sg_mem hx)
  rw [W.π_cEc, π_sg] at this
  exact this.symm

theorem sg_one : P.sg 1 = 1 := by simpa using P.sg_eq (one_mem P.O)

theorem sg_mul {x y : W.X.A} (hx : x ∈ W.K P.n) (hy : y ∈ W.K P.n) :
    P.sg (x * y) = P.sg x * P.sg y := by
  simpa using P.sg_eq (mul_mem (P.sg_mem hx) (P.sg_mem hy))

theorem sg_inv {x : W.X.A} (hx : x ∈ W.K P.n) : P.sg x⁻¹ = (P.sg x)⁻¹ := by
  simpa using P.sg_eq (inv_mem (P.sg_mem hx))

theorem sg_pow {x : W.X.A} (hx : x ∈ W.K P.n) (k : ℕ) : P.sg (x ^ k) = P.sg x ^ k := by
  simpa using P.sg_eq (pow_mem (P.sg_mem hx) k)

/-- The splitting as a homomorphism. -/
def hom : W.K P.n →* W.Ec := MonoidHom.mk' (fun x => P.sg x) fun x y => P.sg_mul x.2 y.2

theorem conj_sg {b : W.Ec} (hb : W.π b ∈ W.K1) {x : W.X.A} (hx : x ∈ W.K P.n) :
    b * P.sg x * b⁻¹ = P.sg (W.π b * x * (W.π b)⁻¹) := by
  simpa using (P.sg_eq (P.conj b hb _ (P.sg_mem hx))).symm

/-- **Lemma 3.** -/
theorem tw_eq_sg {b : W.Ec} (hb : W.π b ∈ W.K P.n) :
    b * (W.cEc b)⁻¹ = P.sg (W.π b * (W.cA (W.π b))⁻¹) := by
  rw [W.tw_congr (P.π_sg (W.π b)).symm]
  have := P.sg_eq (mul_mem (P.sg_mem hb) (inv_mem (P.cEc_sg_mem hb)))
  simpa using this.symm

/-- The level for good elements: `g ≡ 1 mod deep` forces `g` and `[g, c]` into `K(P.n * m)`. -/
def deep (m : Lev) : Lev := (Inv.lev W.I).mul (P.n.mul m)

theorem mem_of_deep {m : Lev} {x : W.X.A} (hx : x ∈ W.K (P.deep m)) :
    x ∈ W.K (P.n.mul m) ∧ x * (W.cA x)⁻¹ ∈ W.K (P.n.mul m) :=
  have h := W.K_anti (dvd_mul_left _ _) hx
  ⟨h, mul_mem h (inv_mem (W.cA_mem_K hx))⟩

theorem le_n (m : Lev) : W.K (P.n.mul m) ≤ W.K P.n := W.K_anti (dvd_mul_right _ _)

theorem le_m (m : Lev) : W.K (P.n.mul m) ≤ W.K m := W.K_anti (dvd_mul_left _ _)

/-! ### Lifts with an odd power in the splitting -/

/-- Some odd power of `b` lies in the image of the splitting. -/
def Odd' (b : W.Ec) : Prop := ∃ k, Odd k ∧ b ^ k ∈ P.O

theorem odd'_of_mem {b : W.Ec} (hb : b ∈ P.O) : P.Odd' b := ⟨1, odd_one, by rwa [pow_one]⟩

theorem eq_of_odd' {a b : W.Ec} (h : W.π a = W.π b) (ha : P.Odd' a) (hb : P.Odd' b) : a = b := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨n, hn, hb⟩ := hb
  exact W.cen2.eq_of_odd P.inj h hm hn ha hb

theorem Odd'.pow {b : W.Ec} (hb : P.Odd' b) (j : ℕ) : P.Odd' (b ^ j) := by
  obtain ⟨m, hm, h⟩ := hb
  exact ⟨m, hm, by rw [← pow_mul, pow_mul']; exact pow_mem h j⟩

theorem Odd'.mul {a b : W.Ec} (ha : P.Odd' a) (hb : P.Odd' b) (h : Commute a b) :
    P.Odd' (a * b) := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨n, hn, hb⟩ := hb
  refine ⟨m * n, hm.mul hn, ?_⟩
  rw [h.mul_pow]
  exact mul_mem (by rw [pow_mul]; exact pow_mem ha n) (by rw [pow_mul']; exact pow_mem hb m)

/-- If `x ^ k ∈ K(n)` with `k` odd, then `x` has a lift with an odd power in `O`. -/
theorem exists_odd' {x : W.X.A} {k : ℕ} (hk : Odd k) (hx : x ^ k ∈ W.K P.n) :
    ∃ b, W.π b = x ∧ P.Odd' b := by
  obtain ⟨z, hz, e⟩ := Cen2.exists_of_eq (π := W.π) (b := W.cen2.lf x ^ k) (b' := P.sg (x ^ k)) (by simp)
  refine ⟨W.cen2.lf x * z, by simp [hz], k, hk, ?_⟩
  rw [W.cen2.pow_mul_cen hz, W.cen2.odd_pow_cen hz hk, ← e]
  exact P.sg_mem hx

/-- The canonical lift of a one-parameter group agrees with the splitting. -/
theorem canL_eq_sg {V : Type*} [AddCommGroup V] [Module ℚ V] (u : Multiplicative V →* W.X.A)
    {x : V} (hx : u (.ofAdd ((1 / 2 : ℚ) • x)) ∈ W.K P.n) :
    W.cen2.canL u (.ofAdd x) = P.sg (u (.ofAdd x)) := by
  rw [Cen2.canL_eq, W.cen2.sqL_eq (P.π_sg _), ← P.sg_mul hx hx, ← W.cen2.π_sqL, ← Cen2.canL_eq,
    W.cen2.π_canL]

end Ctx.Spl

end

end LayerExclusion.L
end
