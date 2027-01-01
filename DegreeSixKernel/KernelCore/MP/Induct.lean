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
public import DegreeSixKernel.KernelCore.MP.Place
public import DegreeSixKernel.KernelCore.MP.Obstr
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # Invariant finite-index subgroups of G(Q) are open -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.deprecated false
namespace KernelCore.MP

noncomputable section

open DegreeSixKernel KernelCore KernelCore.Ord KernelCore.Ap

variable {Z : Setup}

/-- Conjugation by `d ∈ Dˣ` on `G(ℚ)`. -/
def cjX (d : Z.Dˣ) : Z.G →* Z.G where
  toFun g := ⟨d * g * d⁻¹, (mem_G_iff _).2 (by
    have := (mem_G_iff _).1 g.2
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, this, mul_one, ← map_mul,
      Units.mul_inv, map_one])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

@[simp] theorem coe_cjX (d : Z.Dˣ) (g : Z.G) : ((cjX d g : Z.G) : Z.Dˣ) = d * g * d⁻¹ := rfl

theorem cjX_mul (d e : Z.Dˣ) (g : Z.G) : cjX (d * e) g = cjX d (cjX e g) :=
  Subtype.ext (by simp [mul_assoc])

@[simp] theorem cjX_one (g : Z.G) : cjX 1 g = g := Subtype.ext (by simp)

theorem cjX_coe (a g : Z.G) : cjX (a : Z.Dˣ) g = a * g * a⁻¹ := rfl

/-- `N` is normalized by `Dˣ`. -/
def Inv (N : Subgroup Z.G) : Prop := ∀ d : Z.Dˣ, ∀ g ∈ N, cjX d g ∈ N

theorem Inv.normal {N : Subgroup Z.G} (h : Inv N) : N.Normal := ⟨fun g hg a ↦ h a g hg⟩

/-- `N` is open in the topology of the ramified places. -/
def Opn (N : Subgroup Z.G) : Prop := ∃ n : ℕ, n ≠ 0 ∧ ∀ g : Z.G, Z.NearRam n g → g ∈ N

theorem nearRam_left {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {g : Z.G} (h : Z.NearRam (m * n) g) :
    Z.NearRam m g := fun v hv ↦
  Ksub_anti (by rw [← ordN, ← ordN, ordN_mul hm hn]; omega) (h v hv)

theorem nearRam_right {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {g : Z.G} (h : Z.NearRam (m * n) g) :
    Z.NearRam n g := nearRam_left hn hm (mul_comm m n ▸ h)

variable (Z) in
/-- The `Ram`-adic congruence subgroup of level `n`. -/
def FR (n : ℕ) : Subgroup Z.G := ⨅ v, ⨅ _ : Z.Ram v, FG Z v (n.factorization v.prime)

theorem mem_FR {n : ℕ} {g : Z.G} : g ∈ FR Z n ↔ Z.NearRam n g := by
  simp only [FR, Subgroup.mem_iInf]; rfl

/-- The elements of `Dˣ` acting trivially on `M/N`. -/
def kerAct {N M : Subgroup Z.G} (hN : Inv N) (hM : Inv M) : Subgroup Z.Dˣ where
  carrier := {d | ∀ y ∈ M, cjX d y * y⁻¹ ∈ N}
  one_mem' y _ := by simp
  mul_mem' {d e} hd he y hy := by
    have := mul_mem (hd _ (hM e y hy)) (he y hy)
    rw [cjX_mul]; simpa using this
  inv_mem' {d} hd y hy := by
    have := inv_mem (hd _ (hM d⁻¹ y hy))
    rw [← cjX_mul] at this; simpa using this

variable {N M : Subgroup Z.G} {hN : Inv N} {hM : Inv M}

theorem mem_kerAct {d : Z.Dˣ} : d ∈ kerAct hN hM ↔ ∀ y ∈ M, cjX d y * y⁻¹ ∈ N := Iff.rfl

instance : (kerAct hN hM).Normal := ⟨fun d hd e y hy ↦ by
  have := hN e _ (hd _ (hM e⁻¹ y hy))
  rw [map_mul, map_inv, ← cjX_mul e d, ← cjX_mul (e * d), ← cjX_mul e e⁻¹, mul_inv_cancel, cjX_one] at this
  exact this⟩

theorem eq_iff_mem [N.Normal] {a b : Z.G} : (a : Z.G ⧸ N) = b ↔ a * b⁻¹ ∈ N := by
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

instance [N.FiniteIndex] : (kerAct hN hM).FiniteIndex := by
  have := hN.normal
  let f : Z.Dˣ → (Z.G ⧸ N) → (Z.G ⧸ N) := fun d q ↦ QuotientGroup.mk (cjX d q.out)
  have : Finite (Quotient (Setoid.ker f)) :=
    Finite.of_injective _ (Setoid.kerLift_injective f)
  have key : ∀ d e, f d = f e → d⁻¹ * e ∈ kerAct hN hM := fun d e h y _ ↦ by
    have h1 : ((y : Z.G ⧸ N).out : Z.G ⧸ N) = y := QuotientGroup.out_eq' _
    have c : ∀ d, (cjX d (y : Z.G ⧸ N).out : Z.G ⧸ N) = cjX d y := fun d ↦
      eq_iff_mem.2 (by simpa using hN d _ (eq_iff_mem.1 h1))
    have h2 : (cjX e y : Z.G ⧸ N) = cjX d y := by
      rw [← c, ← c]; exact (congrFun h y).symm
    have h3 := hN d⁻¹ _ (eq_iff_mem.1 h2)
    rwa [map_mul, map_inv, ← cjX_mul, ← cjX_mul, inv_mul_cancel, cjX_one] at h3
  have : Finite (Z.Dˣ ⧸ kerAct hN hM) :=
    Finite.of_injective (fun q : Z.Dˣ ⧸ kerAct hN hM ↦ (Quotient.mk (Setoid.ker f) q.out))
      fun a b h ↦ by
        rw [← a.out_eq', ← b.out_eq']
        exact QuotientGroup.eq.2 (key _ _ (Quotient.exact h))
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The quotient map as a `QM`. -/
def qmOf (K : Subgroup Z.Dˣ) [K.Normal] (hK : (-1 : Z.Dˣ) ∈ K) : QM Z.D (Z.Dˣ ⧸ K) where
  q x := open Classical in if h : x = 0 then 1 else QuotientGroup.mk (Units.mk0 x h)
  mul {x y} hx hy := by
    rw [dif_neg hx, dif_neg hy, dif_neg (mul_ne_zero hx hy), ← QuotientGroup.mk_mul]
    exact congrArg _ (Units.ext rfl)
  neg {x} hx := by
    rw [dif_neg hx, dif_neg (neg_ne_zero.2 hx)]
    have : Units.mk0 (-x) (neg_ne_zero.2 hx) = -1 * Units.mk0 x hx := Units.ext (by simp)
    rw [this, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hK, one_mul]

theorem qmOf_coe (K : Subgroup Z.Dˣ) [K.Normal] (hK : (-1 : Z.Dˣ) ∈ K) (d : Z.Dˣ) :
    (qmOf K hK).q d = QuotientGroup.mk d := by
  simp only [qmOf, dif_neg d.ne_zero, Units.mk0_val]

theorem ker_qmOf (K : Subgroup Z.Dˣ) [K.Normal] (hK : (-1 : Z.Dˣ) ∈ K) (d : Z.Dˣ) :
    (qmOf K hK).ker d ↔ d ∈ K := by
  rw [QM.ker, qmOf_coe, QuotientGroup.eq_one_iff]; simp [d.ne_zero]

theorem le_kerAct (hN : Inv N) (hM : Inv M) : N ≤ (kerAct hN hM).comap (DegreeSixKernel.G Z.φ).subtype :=
  fun a ha y _ ↦ by
    have := hN.normal
    show a * y * a⁻¹ * y⁻¹ ∈ N
    rw [mul_assoc, mul_assoc, ← mul_assoc y]
    exact mul_mem ha (this.conj_mem _ (inv_mem ha) y)

/-- A minimal invariant subgroup above `N`. -/
theorem exists_min (hN : Inv N) [N.FiniteIndex] (htop : N ≠ ⊤) :
    ∃ M : Subgroup Z.G, Inv M ∧ N < M ∧ ∀ L, Inv L → N ≤ L → L ≤ M → L = N ∨ L = M := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ M : Subgroup Z.G, Inv M ∧ N < M ∧ M.index = n
  have hP : ∃ n, P n := ⟨_, ⊤, fun _ _ _ ↦ trivial, htop.lt_top, rfl⟩
  have le : ∀ {L : Subgroup Z.G}, N ≤ L → L.index ≤ N.index := fun h ↦
    Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le h)
  obtain ⟨M, hM, hlt, hi⟩ := Nat.findGreatest_spec (P := P) (m := (⊤ : Subgroup Z.G).index)
    (le le_top) ⟨⊤, fun _ _ _ ↦ trivial, htop.lt_top, rfl⟩
  refine ⟨M, hM, hlt, fun L hL h1 h2 ↦ or_iff_not_imp_left.2 fun hne ↦ ?_⟩
  have := Subgroup.finiteIndex_of_le h1
  by_contra hne'
  have hlt' : N < L := lt_of_le_of_ne h1 (Ne.symm hne)
  have := Nat.le_findGreatest (P := P) (le h1) ⟨L, hL, hlt', rfl⟩
  have := Subgroup.index_strictAnti (lt_of_le_of_ne h2 hne')
  omega

theorem opn_of_kerAct (hN : Inv N) (hM : Inv M) [N.FiniteIndex] (hO : Opn M)
    (hC : ∀ y ∈ M, (y : Z.Dˣ) ∈ kerAct hN hM → y ∈ N) : Opn N := by
  have hK : (-1 : Z.Dˣ) ∈ kerAct hN hM := fun y _ ↦ by
    rw [show cjX (-1) y = y from Subtype.ext (by simp)]; simp
  have : CharZero Z.D := charZero_of_injective_algebraMap (algebraMap ℚ Z.D).injective
  obtain ⟨k, hk0, hk⟩ := QM.opn_ker (fun K ↦ ∃ k : ℕ, k ≠ 0 ∧ ∀ g : Z.G, Z.NearRam k g → K (val g))
    ⟨1, one_ne_zero, fun g _ ↦ (g : Z.Dˣ).ne_zero⟩
    (fun ⟨k, hk0, h⟩ ⟨k', hk0', h'⟩ hL ↦ ⟨k * k', mul_ne_zero hk0 hk0', fun g hg ↦
      hL _ (h g (nearRam_left hk0 hk0' hg)) (h' g (nearRam_right hk0 hk0' hg))⟩)
    (fun T K h ↦ let ⟨k, hk0, hk⟩ := exists_dm_of_vt T (T.neg h)
      ⟨k, hk0, fun g hg ↦ by simpa [vec] using hk _ hg⟩)
    (qmOf (kerAct hN hM) hK) (by
      rintro _ ⟨x, hx, rfl⟩ hc
      obtain ⟨d, rfl⟩ : ∃ d : Z.Dˣ, (d : Z.D) = x := ⟨Units.mk0 x hx, rfl⟩
      rw [qmOf_coe, QuotientGroup.eq_one_iff]
      intro y hy
      refine hC _ (mul_mem (hM d y hy) (inv_mem hy)) ?_
      have := hc _ ((qmOf _ hK).mem_im (y : Z.Dˣ).ne_zero)
      rw [qmOf_coe, qmOf_coe] at this
      rw [← QuotientGroup.eq_one_iff]
      show (QuotientGroup.mk (d * y * d⁻¹ * (y : Z.Dˣ)⁻¹) : Z.Dˣ ⧸ kerAct hN hM) = 1
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, this.eq]; group)
  obtain ⟨j, hj0, hj⟩ := hO
  exact ⟨k * j, mul_ne_zero hk0 hj0, fun g hg ↦ hC g (hj g (nearRam_right hk0 hj0 hg))
    ((ker_qmOf _ hK g).1 (hk g (nearRam_left hk0 hj0 hg)))⟩

/-- The abelian step. -/
theorem opn_of_abelian (hA : AbelianMP Z) [N.Normal] [N.FiniteIndex] {k : ℕ} (hk0 : k ≠ 0)
    (hc : ∀ a b : Z.G, Z.NearRam k a → Z.NearRam k b → a * b * a⁻¹ * b⁻¹ ∈ N) : Opn N := by
  let φ : FR Z k →* Z.G ⧸ N := (QuotientGroup.mk' N).comp (FR Z k).subtype
  let _ : CommGroup φ.range :=
    { (inferInstance : Group φ.range) with
      mul_comm := by
        rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
        apply Subtype.ext
        change ((a * b : Z.G) : Z.G ⧸ N) = ((b * a : Z.G) : Z.G ⧸ N)
        rw [eq_iff_mem]
        simpa [mul_assoc] using hc a b (mem_FR.1 a.2) (mem_FR.1 b.2) }
  obtain ⟨m, hm0, hm⟩ := hA k hk0 (FR Z k) (fun _ ↦ mem_FR) φ.range φ.rangeRestrict
  refine ⟨k * m, mul_ne_zero hk0 hm0, fun g hg ↦ ?_⟩
  have := congrArg Subtype.val (hm ⟨g, mem_FR.2 (nearRam_left hk0 hm0 hg)⟩
    (nearRam_right hk0 hm0 hg))
  exact (QuotientGroup.eq_one_iff g).1 this

/-- Every invariant subgroup of finite index is open. -/
theorem opn_of_inv (hA : AbelianMP Z) (N : Subgroup Z.G) (hN : Inv N) [N.FiniteIndex] : Opn N := by
  induction hn : N.index using Nat.strong_induction_on generalizing N with
  | _ n ih =>
  subst hn
  by_cases htop : N = ⊤
  · exact ⟨1, one_ne_zero, fun g _ ↦ htop ▸ trivial⟩
  obtain ⟨M, hM, hlt, hmin⟩ := exists_min hN htop
  have := Subgroup.finiteIndex_of_le hlt.le
  have hO := ih _ (Subgroup.index_strictAnti hlt) M hM rfl
  rcases hmin (M ⊓ (kerAct hN hM).comap (DegreeSixKernel.G Z.φ).subtype)
    (fun d g hg ↦ ⟨hM d g hg.1, (inferInstance : (kerAct hN hM).Normal).conj_mem _ hg.2 d⟩)
    (le_inf hlt.le (le_kerAct hN hM)) inf_le_left with h | h
  · exact opn_of_kerAct hN hM hO fun y hy hy' ↦ h ▸ ⟨hy, hy'⟩
  · obtain ⟨k, hk0, hk⟩ := hO
    have := hN.normal
    refine opn_of_abelian hA hk0 fun a b ha hb ↦ ?_
    have : a ∈ M ⊓ (kerAct hN hM).comap (DegreeSixKernel.G Z.φ).subtype := by rw [h]; exact hk a ha
    exact this.2 b (hk b hb)

end

end KernelCore.MP
end
