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

public import QuaternionKernel.Hyperbolic.Product
public import QuaternionKernel.Defs.Completion

/-!
# The archimedean group and space of a quaternion algebra

For `Q : Alg` and `w : Q.Inf`, `archEmb Q w : Q.k →+* ArchF (archB Q w)` is the embedding at
`w` and `archSpl Q w` identifies `D ⊗ k_w` with `2 × 2` matrices. `toGInf Q : Q.G →* GInf _`
is the diagonal embedding, through which `Q.G` acts on `HInf (archB Q)`.
-/

@[expose] public section

namespace QuaternionKernel.Hyperbolic

open RCLike Real NumberField NumberField.InfinitePlace

noncomputable section

/-! ## An explicit splitting -/

/-- A splitting of `(a, b)_F` given by `b = s² - a t²`. -/
structure Spl {F : Type} [Field F] (a b : F) where
  s : F
  t : F
  eq : s ^ 2 - a * t ^ 2 = b
  ha : a ≠ 0
  hb : b ≠ 0

namespace Spl

variable {F : Type} [Field F] {a b : F} (σ : Spl a b)

/-- The matrix of a quaternion. -/
def toM (x : Quat a b) : Matrix (Fin 2) (Fin 2) F :=
  !![x.re + σ.s * x.imJ + a * σ.t * x.imK, a * x.imI - a * σ.t * x.imJ - a * σ.s * x.imK;
     x.imI + σ.t * x.imJ + σ.s * x.imK, x.re - σ.s * x.imJ - a * σ.t * x.imK]

/-- The quaternion of a matrix. -/
def ofM (m : Matrix (Fin 2) (Fin 2) F) : Quat a b :=
  ⟨(m 0 0 + m 1 1) / 2, (m 0 1 / a + m 1 0) / 2,
    (σ.s * ((m 0 0 - m 1 1) / 2) + a * σ.t * ((m 0 1 / a - m 1 0) / 2)) / b,
    (-σ.t * ((m 0 0 - m 1 1) / 2) - σ.s * ((m 0 1 / a - m 1 0) / 2)) / b⟩

theorem det_toM (x : Quat a b) : (σ.toM x).det = nrd x := by
  rw [toM, Matrix.det_fin_two_of, nrd]
  linear_combination (a * x.imK ^ 2 - x.imJ ^ 2) * σ.eq

theorem trace_toM (x : Quat a b) : σ.toM x 0 0 + σ.toM x 1 1 = trd x := by
  simp [toM, trd]; ring

theorem toM_mul (x y : Quat a b) : σ.toM (x * y) = σ.toM x * σ.toM y := by
  have h := σ.eq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toM, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(x.imJ * y.imJ) + a * (x.imK * y.imK)) * h
  · linear_combination (a * (x.imJ * y.imK - x.imK * y.imJ)) * h
  · linear_combination (x.imJ * y.imK - x.imK * y.imJ) * h
  · linear_combination (-(x.imJ * y.imJ) + a * (x.imK * y.imK)) * h

theorem toM_one : σ.toM 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM]

theorem toM_add (x y : Quat a b) : σ.toM (x + y) = σ.toM x + σ.toM y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM] <;> ring

variable [CharZero F]

theorem ofM_toM (x : Quat a b) : σ.ofM (σ.toM x) = x := by
  have := σ.ha; have := σ.hb; have h := σ.eq
  ext <;> simp [toM, ofM] <;> field_simp <;> first
    | ring1
    | linear_combination (2 * x.imJ) * h
    | linear_combination (2 * x.imK) * h

theorem toM_ofM (m : Matrix (Fin 2) (Fin 2) F) : σ.toM (σ.ofM m) = m := by
  have := σ.ha; have := σ.hb; have h := σ.eq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toM, ofM] <;> field_simp <;> first
    | linear_combination (m 0 0 - m 1 1) * h
    | linear_combination (m 0 1 - a * m 1 0) * h
    | linear_combination (a * m 1 0 - m 0 1) * h
    | linear_combination (m 1 1 - m 0 0) * h

/-- The induced group isomorphism. -/
def equiv : SL1 a b ≃* SL2 F where
  toFun g := ⟨σ.toM g.val, by rw [det_toM, g.norm_eq]⟩
  invFun g := ⟨σ.ofM g.1, by rw [← det_toM, toM_ofM]; exact g.2⟩
  left_inv g := SL1.ext (σ.ofM_toM _)
  right_inv g := Subtype.ext (σ.toM_ofM _)
  map_mul' g h := Subtype.ext (σ.toM_mul _ _)

theorem tr2_equiv (g : SL1 a b) : tr2 (σ.equiv g) = g.tr := σ.trace_toM g.val

end Spl

theorem nonempty_spl_real {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ∨ 0 < b) :
    Nonempty (Spl a b) := by
  rcases h with h | h
  · have hc : √a ≠ 0 := (sqrt_pos.2 h).ne'
    have h2 := sq_sqrt h.le
    refine ⟨⟨(b + 1) / 2, (b - 1) / 2 / √a, ?_, ha, hb⟩⟩
    rw [div_pow ((b - 1) / 2), h2]; field_simp; ring
  · exact ⟨⟨√b, 0, by simp [sq_sqrt h.le], ha, hb⟩⟩

theorem nonempty_spl_complex {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : Nonempty (Spl a b) := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) two_pos
  exact ⟨⟨c, 0, by simp [hc], ha, hb⟩⟩

/-! ## One archimedean place -/

/-- The inclusion of an archimedean field into `ℂ`. -/
def ArchF.toC : ∀ b : Bool, ArchF b →+* ℂ
  | true => Complex.ofRealHom
  | false => RingHom.id ℂ

theorem ArchF.norm_toC : ∀ (b : Bool) (x : ArchF b), ‖ArchF.toC b x‖ = ‖x‖
  | true, x => Complex.norm_real x
  | false, _ => rfl

instance ArchF.charZero : ∀ b : Bool, CharZero (ArchF b)
  | true => inferInstanceAs (CharZero ℝ)
  | false => inferInstanceAs (CharZero ℂ)

/-- The data attached to one split archimedean place. -/
structure ArchPlace {k : Type} [Field k] (a b : k) (w : InfinitePlace k) (c : Bool) where
  emb : k →+* ArchF c
  toC_emb : ∀ x, ArchF.toC c (emb x) = w.embedding x
  spl : Spl (emb a) (emb b)

theorem ArchPlace.norm_emb {k : Type} [Field k] {a b : k} {w : InfinitePlace k} {c : Bool}
    (P : ArchPlace a b w c) (x : k) : ‖P.emb x‖ = w x := by
  rw [← ArchF.norm_toC, P.toC_emb, norm_embedding_eq]

theorem nonempty_archPlace {k : Type} [Field k] {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (w : InfinitePlace k) (hw : ¬ (w.IsReal ∧ (w.embedding a).re < 0 ∧ (w.embedding b).re < 0))
    (c : Bool) (hc : c = true ↔ w.IsReal) : Nonempty (ArchPlace a b w c) := by
  cases c
  · exact ⟨⟨w.embedding, fun _ => rfl, (nonempty_spl_complex ((map_ne_zero w.embedding).2 ha)
      ((map_ne_zero w.embedding).2 hb)).some⟩⟩
  · have hr := hc.1 rfl
    let f := embedding_of_isReal hr
    have hfa : f a ≠ 0 := (map_ne_zero f).2 ha
    have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
    have hpos : 0 < f a ∨ 0 < f b := by
      by_contra hn
      push Not at hn
      refine hw ⟨hr, ?_, ?_⟩
      · rw [← embedding_of_isReal_apply hr]; exact lt_of_le_of_ne hn.1 hfa
      · rw [← embedding_of_isReal_apply hr]; exact lt_of_le_of_ne hn.2 hfb
    exact ⟨⟨f, embedding_of_isReal_apply hr, (nonempty_spl_real hfa hfb hpos).some⟩⟩

/-! ## The product over `Inf` -/

variable (Q : Alg)

theorem alg_a_ne : Q.a ≠ 0 := fun h =>
  one_ne_zero (congrArg QuaternionAlgebra.imI (Q.aniso ⟨0, 1, 0, 0⟩ (by simp [nrd, h])))

theorem alg_b_ne : Q.b ≠ 0 := fun h =>
  one_ne_zero (congrArg QuaternionAlgebra.imJ (Q.aniso ⟨0, 0, 1, 0⟩ (by simp [nrd, h])))

open Classical in
/-- Whether the place `w` is real. -/
def archB (w : Q.Inf) : Bool := decide w.1.IsReal

theorem archB_eq_true {w : Q.Inf} : archB Q w = true ↔ w.1.IsReal := by simp [archB]

/-- The growth exponent `e_w = [k_w : ℝ]`. -/
theorem growth_archB (w : Q.Inf) : growth (ArchF (archB Q w)) = w.1.mult := by
  have h := archB_eq_true Q (w := w)
  generalize archB Q w = c at h
  cases c
  · rw [growth_archF_false, mult_isComplex ⟨w.1, not_isReal_iff_isComplex.1 (by simpa using h)⟩]
  · rw [growth_archF_true, mult_isReal ⟨w.1, h.1 rfl⟩]

/-- The data at `w`. -/
def archPlace (w : Q.Inf) : ArchPlace Q.a Q.b w.1 (archB Q w) :=
  (nonempty_archPlace (alg_a_ne Q) (alg_b_ne Q) w.1 w.2 _ (archB_eq_true Q)).some

/-- The embedding `k → k_w`. -/
abbrev archEmb (w : Q.Inf) : Q.k →+* ArchF (archB Q w) := (archPlace Q w).emb

theorem toC_archEmb (w : Q.Inf) (x : Q.k) : ArchF.toC _ (archEmb Q w x) = w.1.embedding x :=
  (archPlace Q w).toC_emb x

@[simp] theorem norm_archEmb (w : Q.Inf) (x : Q.k) : ‖archEmb Q w x‖ = w.1 x :=
  (archPlace Q w).norm_emb x

/-- The local group `SL₁(D ⊗ k_w) ≃ SL(2, k_w)`. -/
def archEquiv (w : Q.Inf) : SL1 (archEmb Q w Q.a) (archEmb Q w Q.b) ≃* SL2 (ArchF (archB Q w)) :=
  (archPlace Q w).spl.equiv

/-- `G_inf = ∏_{w ∈ Inf} SL(2, k_w)`. -/
abbrev GArch : Type := GInf (archB Q)

/-- `∏_{w ∈ Inf} H_w`. -/
abbrev HArch : Type := HInf (archB Q)

/-- The embedding `G(k) → G_inf`. -/
def toGArch : Q.G →* GArch Q where
  toFun g w := archEquiv Q w (SL1.map (archEmb Q w) g)
  map_one' := funext fun w => by simp
  map_mul' g h := funext fun w => by simp

theorem tr2_toGArch (g : Q.G) (w : Q.Inf) : tr2 (toGArch Q g w) = archEmb Q w g.tr := by
  refine ((archPlace Q w).spl.tr2_equiv _).trans ?_
  simp [SL1.tr, SL1.map, trd, map_ofNat]

theorem norm_tr2_toGArch (g : Q.G) (w : Q.Inf) : ‖tr2 (toGArch Q g w)‖ = w.1 g.tr := by
  rw [tr2_toGArch, norm_archEmb]

instance : MulAction Q.G (HArch Q) := MulAction.compHom _ (toGArch Q)

variable {Q}

theorem smul_hArch (g : Q.G) (x : HArch Q) : g • x = toGArch Q g • x := rfl

@[simp] theorem dist_smul_hArch (g : Q.G) (x y : HArch Q) : dist (g • x) (g • y) = dist x y :=
  HInf.dist_smul _ _ _

@[simp] theorem d_smul_hArch (g : Q.G) (x y : HArch Q) (w : Q.Inf) :
    HInf.d (g • x) (g • y) w = HInf.d x y w := HInf.d_smul _ _ _ _

/-- The flat of the centralizer of an element of `G(k)` with `|tr g|_w > 2` at all `w ∈ Inf`. -/
theorem exists_flat_arch {g : Q.G} (hg : ∀ w : Q.Inf, 2 < w.1 g.tr) :
    ∃ h : GArch Q, HInf.InFlatTorus h (toGArch Q g) ∧
      ∀ m : Q.G, m * g = g * m → HInf.InFlatTorus h (toGArch Q m) := by
  obtain ⟨h, H, hm⟩ := HInf.exists_flat (g := toGArch Q g) fun w => by
    rw [norm_tr2_toGArch]; exact hg w
  exact ⟨h, H, fun m e => hm _ (by rw [← map_mul, e, map_mul])⟩

/-- `|lg g w|` computed from any complex root of `Z² - tr(g) Z + 1` at `w`. -/
theorem abs_lg_eq {h : GArch Q} {g : Q.G} (H : HInf.InFlatTorus h (toGArch Q g)) (w : Q.Inf)
    {τ : ℂ} (hτ : τ ^ 2 - w.1.embedding g.tr * τ + 1 = 0) :
    |2 * log ‖τ‖| = |HInf.lg h (toGArch Q g) w| := by
  refine abs_tlen_eq_of_root_complex (ArchF.toC _) (ArchF.norm_toC _) (H w).ne_zero ?_
  rwa [← (H w).tr2_eq, tr2_toGArch, toC_archEmb]

end

end QuaternionKernel.Hyperbolic
