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

public import HyperbolicWaveMap.Interface

/-!
# Radial fields on `R^{1+3}`

Calculus for radial fields, and the self-similar and exterior fields in three dimensions.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

@[expose] public section

section
/-! ## Calculus for radial fields on `R^{1+3}` -/

open Set Filter Topology Complex
open scoped ContDiff
open HyperbolicWaveMap

namespace WaveMapProof.Frame

noncomputable section

/-- `i`-th unit vector. -/
def ev (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

/-- First and second partial derivatives of `Z` on the set `O`, given explicitly. -/
structure Jet (O : Set (ℝ × E3)) (Z Zt Ztt : Field) (Zx Zxx : Fin 3 → Field) : Prop where
  ht : ∀ p ∈ O, HasDerivAt (fun s => Z (s, p.2)) (Zt p) p.1
  htt : ∀ p ∈ O, HasDerivAt (fun s => Zt (s, p.2)) (Ztt p) p.1
  hx : ∀ p ∈ O, ∀ i, HasDerivAt (fun r : ℝ => Z (p.1, p.2 + r • ev i)) (Zx i p) 0
  hxx : ∀ p ∈ O, ∀ i, HasDerivAt (fun r : ℝ => Zx i (p.1, p.2 + r • ev i)) (Zxx i p) 0

theorem dt_eq {Z : Field} {p : ℝ × E3} {d : ℂ} (hp : -1 ≤ p.1)
    (h : HasDerivAt (fun s => Z (s, p.2)) d p.1) : dt Z p = d :=
  h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hp)

theorem dx_eq {Z : Field} {p : ℝ × E3} {d : ℂ} {i : Fin 3}
    (h : HasDerivAt (fun r : ℝ => Z (p.1, p.2 + r • ev i)) d 0) : dx i Z p = d := h.deriv

theorem line_cont (p : ℝ × E3) (i : Fin 3) :
    Continuous fun r : ℝ => ((p.1, p.2 + r • ev i) : ℝ × E3) := by fun_prop

theorem tline_cont (p : ℝ × E3) : Continuous fun s : ℝ => ((s, p.2) : ℝ × E3) := by fun_prop

namespace Jet
variable {O : Set (ℝ × E3)} {Z Zt Ztt : Field} {Zx Zxx : Fin 3 → Field}

theorem dt_eq' (J : Jet O Z Zt Ztt Zx Zxx) {p : ℝ × E3} (hp : p ∈ O) (h1 : -1 ≤ p.1) :
    dt Z p = Zt p := dt_eq h1 (J.ht p hp)

theorem dx_eq' (J : Jet O Z Zt Ztt Zx Zxx) {p : ℝ × E3} (hp : p ∈ O) (i : Fin 3) :
    dx i Z p = Zx i p := dx_eq (J.hx p hp i)

theorem dtt_eq (J : Jet O Z Zt Ztt Zx Zxx) (hO : IsOpen O) {p : ℝ × E3} (hp : p ∈ O)
    (h1 : -1 ≤ p.1) : dt (dt Z) p = Ztt p := by
  have hev : ∀ᶠ s in 𝓝 p.1, ((s, p.2) : ℝ × E3) ∈ O :=
    (tline_cont p).continuousAt.eventually_mem (hO.mem_nhds hp)
  have : (fun s => dt Z (s, p.2)) =ᶠ[𝓝[Ici (-1)] p.1] fun s => Zt (s, p.2) := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs1
    exact J.dt_eq' hs hs1
  exact ((J.htt p hp).hasDerivWithinAt.congr_of_eventuallyEq this
    (J.dt_eq' hp h1)).derivWithin (uniqueDiffOn_Ici _ _ h1)

theorem dxx_eq (J : Jet O Z Zt Ztt Zx Zxx) (hO : IsOpen O) {p : ℝ × E3} (hp : p ∈ O)
    (i : Fin 3) : dx i (dx i Z) p = Zxx i p := by
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ((p.1, p.2 + r • ev i) : ℝ × E3) ∈ O :=
    (line_cont p i).continuousAt.eventually_mem (by simpa using hO.mem_nhds hp)
  refine dx_eq ((J.hxx p hp i).congr_of_eventuallyEq ?_)
  filter_upwards [hev] with r hr
  exact J.dx_eq' hr i

theorem box_eq (J : Jet O Z Zt Ztt Zx Zxx) (hO : IsOpen O) {p : ℝ × E3} (hp : p ∈ O)
    (h1 : -1 ≤ p.1) : box Z p = -Ztt p + ∑ i, Zxx i p := by
  simp only [box, J.dtt_eq hO hp h1, J.dxx_eq hO hp]

theorem dot_eq (J : Jet O Z Zt Ztt Zx Zxx) {p : ℝ × E3} (hp : p ∈ O)
    (h1 : -1 ≤ p.1) : HyperbolicWaveMap.dot Z p = -Zt p ^ 2 + ∑ i, Zx i p ^ 2 := by
  simp only [HyperbolicWaveMap.dot, J.dt_eq' hp h1, J.dx_eq' hp]

end Jet

/-! ### Fields depending on `(t, |x|²)` -/

theorem normsq_line (x : E3) (i : Fin 3) (r : ℝ) :
    ‖x + r • ev i‖ ^ 2 = ‖x‖ ^ 2 + 2 * x i * r + r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> simp [ev, Fin.sum_univ_three] <;> ring

theorem sum_sq (x : E3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm

theorem hasDerivAt_normsq_line (x : E3) (i : Fin 3) :
    HasDerivAt (fun r : ℝ => ‖x + r • ev i‖ ^ 2) (2 * x i) 0 := by
  simp only [normsq_line]
  have := (((hasDerivAt_id' (0:ℝ)).const_mul (2 * x i)).const_add (‖x‖ ^ 2)).add
    ((hasDerivAt_id' (0:ℝ)).pow 2)
  exact this.congr_deriv (by simp)

theorem hasDerivAt_coord_line (x : E3) (i : Fin 3) :
    HasDerivAt (fun r : ℝ => (x + r • ev i) i) 1 0 := by
  simpa [ev] using (hasDerivAt_id' (0:ℝ)).const_add (x i)

/-- Lift of a function of `(t, s)` to `s = |x|²`. -/
def lift (V : ℝ → ℝ → ℂ) : Field := fun p => V p.1 (‖p.2‖ ^ 2)

/-- Partial derivatives of a function of `(t, s)` on `U`. -/
structure Jet2 (U : Set (ℝ × ℝ)) (V Vt Vs Vtt Vss : ℝ → ℝ → ℂ) : Prop where
  ht : ∀ q ∈ U, HasDerivAt (fun t => V t q.2) (Vt q.1 q.2) q.1
  htt : ∀ q ∈ U, HasDerivAt (fun t => Vt t q.2) (Vtt q.1 q.2) q.1
  hs : ∀ q ∈ U, HasDerivAt (fun s => V q.1 s) (Vs q.1 q.2) q.2
  hss : ∀ q ∈ U, HasDerivAt (fun s => Vs q.1 s) (Vss q.1 q.2) q.2

/-- `(t, |x|²)`. -/
def proj (p : ℝ × E3) : ℝ × ℝ := (p.1, ‖p.2‖ ^ 2)

theorem proj_cont : Continuous proj := by unfold proj; fun_prop

theorem comp_line {f : ℝ → ℂ} {d : ℂ} (x : E3) (i : Fin 3) (h : HasDerivAt f d (‖x‖ ^ 2)) :
    HasDerivAt (fun r : ℝ => f (‖x + r • ev i‖ ^ 2)) (((2 * x i : ℝ) : ℂ) * d) 0 := by
  have h' : HasDerivAt f d ((fun r : ℝ => ‖x + r • ev i‖ ^ 2) 0) := by simpa using h
  have := HasDerivAt.scomp (h := fun r : ℝ => ‖x + r • ev i‖ ^ 2) (0:ℝ) h'
    (hasDerivAt_normsq_line x i)
  exact this.congr_deriv (Complex.real_smul)

theorem Jet2.jet {U : Set (ℝ × ℝ)} {V Vt Vs Vtt Vss : ℝ → ℝ → ℂ} (J : Jet2 U V Vt Vs Vtt Vss) :
    Jet (proj ⁻¹' U) (lift V) (lift Vt) (lift Vtt)
      (fun i p => ((2 * p.2 i : ℝ) : ℂ) * lift Vs p)
      (fun i p => 2 * lift Vs p + ((4 * p.2 i ^ 2 : ℝ) : ℂ) * lift Vss p) where
  ht p hp := J.ht _ hp
  htt p hp := J.htt _ hp
  hx p hp i := comp_line p.2 i (J.hs _ hp)
  hxx p hp i := by
    have h1 := ((hasDerivAt_coord_line p.2 i).const_mul 2).ofReal_comp
    have h2 := comp_line p.2 i (f := fun s => Vs p.1 s) (J.hss _ hp)
    refine (h1.mul h2).congr_deriv ?_
    simp only [lift, proj, zero_smul, add_zero]
    push_cast; ring

theorem sum_xx (x : E3) (a b : ℂ) :
    ∑ i : Fin 3, (2 * a + ((4 * x i ^ 2 : ℝ) : ℂ) * b) = 6 * a + ((4 * ‖x‖ ^ 2 : ℝ) : ℂ) * b := by
  rw [← sum_sq, Fin.sum_univ_three, Fin.sum_univ_three]; push_cast; ring

theorem sum_x (x : E3) (a : ℂ) :
    ∑ i : Fin 3, (((2 * x i : ℝ) : ℂ) * a) ^ 2 = ((4 * ‖x‖ ^ 2 : ℝ) : ℂ) * a ^ 2 := by
  rw [← sum_sq, Fin.sum_univ_three, Fin.sum_univ_three]; push_cast; ring

/-- The wave map equation for a radial field, in terms of `(t, |x|²)`. -/
theorem Jet2.eqn {U : Set (ℝ × ℝ)} {V Vt Vs Vtt Vss : ℝ → ℝ → ℂ} (J : Jet2 U V Vt Vs Vtt Vss)
    (hU : IsOpen U) {Z : Field} (hZ : EqOn Z (lift V) (proj ⁻¹' U)) {p : ℝ × E3}
    (hp : proj p ∈ U) (h1 : -1 ≤ p.1)
    (he : -Vtt p.1 (‖p.2‖ ^ 2) + (6 * Vs p.1 (‖p.2‖ ^ 2) +
        ((4 * ‖p.2‖ ^ 2 : ℝ) : ℂ) * Vss p.1 (‖p.2‖ ^ 2)) =
      -I * (-Vt p.1 (‖p.2‖ ^ 2) ^ 2 + ((4 * ‖p.2‖ ^ 2 : ℝ) : ℂ) * Vs p.1 (‖p.2‖ ^ 2) ^ 2) /
        ((V p.1 (‖p.2‖ ^ 2)).im : ℂ)) :
    dt Z p = Vt p.1 (‖p.2‖ ^ 2) ∧ box Z p = -I * HyperbolicWaveMap.dot Z p / ((Z p).im : ℂ) := by
  have hO : IsOpen (proj ⁻¹' U) := hU.preimage proj_cont
  have K := J.jet
  have K' : Jet (proj ⁻¹' U) Z (lift Vt) (lift Vtt)
      (fun i p => ((2 * p.2 i : ℝ) : ℂ) * lift Vs p)
      (fun i p => 2 * lift Vs p + ((4 * p.2 i ^ 2 : ℝ) : ℂ) * lift Vss p) := by
    refine ⟨fun q hq => ?_, K.htt, fun q hq i => ?_, K.hxx⟩
    · refine (K.ht q hq).congr_of_eventuallyEq ?_
      filter_upwards [(tline_cont q).continuousAt.eventually_mem (hO.mem_nhds hq)] with s hs
      exact hZ hs
    · refine (K.hx q hq i).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ((q.1, q.2 + r • ev i) : ℝ × E3) ∈ proj ⁻¹' U :=
        (line_cont q i).continuousAt.eventually_mem (by simpa using hO.mem_nhds hq)
      filter_upwards [hev] with r hr
      exact hZ hr
  refine ⟨K'.dt_eq' hp h1, ?_⟩
  rw [K'.box_eq hO hp h1, K'.dot_eq hp h1, hZ hp]
  simp only [lift]
  rw [sum_xx, sum_x]
  exact he

end

end WaveMapProof.Frame
end

section
/-! ## The self-similar field solves the wave map equation -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame

noncomputable section

theorem hd_comp {f : ℝ → ℂ} {d : ℂ} {h : ℝ → ℝ} {h' x : ℝ} (hf : HasDerivAt f d (h x))
    (hh : HasDerivAt h h' x) : HasDerivAt (fun y => f (h y)) ((h' : ℂ) * d) x :=
  (HasDerivAt.scomp x hf hh).congr_deriv Complex.real_smul

theorem hd_ofReal {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => (f y : ℂ)) (f' : ℂ) x := hf.ofReal_comp

theorem hd_mul {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun y => f y * g y) (f' * g x + f x * g') x :=
  hf.mul hg

theorem hd_add {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun y => f y + g y) (f' + g') x := hf.add hg

theorem hd_sub {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun y => f y - g y) (f' - g') x := hf.sub hg

theorem hd_cmul (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => c * f y) (c * f') x := hf.const_mul c

section
variable (w : ℝ) (g g1 g2 : ℝ → ℂ)

/-- `(-t)^w`. -/
def mm (t : ℝ) : ℂ := (((-t) ^ w : ℝ) : ℂ)

def iV (t s : ℝ) : ℂ := mm w t * g (s / t ^ 2)
def iA (φ : ℝ) : ℂ := (w : ℂ) * g φ - ((2 * φ : ℝ) : ℂ) * g1 φ
def iVt (t s : ℝ) : ℂ := ((1 / t : ℝ) : ℂ) * mm w t * iA w g g1 (s / t ^ 2)
def iVs (t s : ℝ) : ℂ := ((1 / t ^ 2 : ℝ) : ℂ) * mm w t * g1 (s / t ^ 2)
def iVss (t s : ℝ) : ℂ := ((1 / t ^ 4 : ℝ) : ℂ) * mm w t * g2 (s / t ^ 2)
def iVtt (t s : ℝ) : ℂ :=
  ((1 / t ^ 2 : ℝ) : ℂ) * mm w t * (((w - 1 : ℝ) : ℂ) * iA w g g1 (s / t ^ 2) -
    ((2 * (s / t ^ 2) : ℝ) : ℂ) * (((w - 2 : ℝ) : ℂ) * g1 (s / t ^ 2) -
      ((2 * (s / t ^ 2) : ℝ) : ℂ) * g2 (s / t ^ 2)))

variable {w g g1 g2}

theorem hd_mm {t : ℝ} (ht : t < 0) : HasDerivAt (mm w) (((w / t : ℝ) : ℂ) * mm w t) t := by
  have h0 : 0 < -t := by linarith
  have h := (hasDerivAt_neg t).rpow_const (p := w) (Or.inl h0.ne')
  have e : (-t) ^ (w - 1) = (-t) ^ w / (-t) := Real.rpow_sub_one h0.ne' w
  have ht' : t ≠ 0 := ht.ne
  refine (hd_ofReal h).congr_deriv ?_
  rw [mm, ← ofReal_mul, e]; congr 1; field_simp

theorem hd_phi {t : ℝ} (ht : t < 0) (s : ℝ) :
    HasDerivAt (fun t => s / t ^ 2) (-2 * (s / t ^ 2) / t) t := by
  have ht' : t ≠ 0 := ht.ne
  have := (hasDerivAt_const t s).div ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 ht')
  refine this.congr_deriv ?_
  simp; field_simp

theorem hd_inv {t : ℝ} (ht : t < 0) : HasDerivAt (fun t : ℝ => 1 / t) (-1 / t ^ 2) t := by
  have := (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht.ne
  exact this.congr_deriv (by simp)

theorem inner_jet {U : Set (ℝ × ℝ)} (hU : ∀ q ∈ U, q.1 < 0) (h1 : ∀ φ, HasDerivAt g (g1 φ) φ)
    (h2 : ∀ φ, HasDerivAt g1 (g2 φ) φ) :
    Jet2 U (iV w g) (iVt w g g1) (iVs w g1)
      (iVtt w g g1 g2) (iVss w g2) where
  ht := by
    rintro ⟨t, s⟩ hq
    have ht : t < 0 := hU _ hq
    dsimp only
    have := hd_mul (hd_mm (w := w) ht) (hd_comp (h := fun t => s / t ^ 2) (h1 _) (hd_phi ht s))
    refine this.congr_deriv ?_
    simp only [iVt, iA]; push_cast; ring
  htt := by
    rintro ⟨t, s⟩ hq
    have ht : t < 0 := hU _ hq
    dsimp only
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne
    have dφ := hd_phi ht s
    have dA : HasDerivAt (iA w g g1) (((w - 2 : ℝ) : ℂ) * g1 (s / t ^ 2) -
        ((2 * (s / t ^ 2) : ℝ) : ℂ) * g2 (s / t ^ 2)) (s / t ^ 2) := by
      refine (hd_sub (hd_cmul _ (h1 _)) (hd_mul (hd_ofReal ((hasDerivAt_id' _).const_mul 2))
        (h2 _))).congr_deriv ?_
      push_cast; ring
    have := hd_mul (hd_mul (hd_ofReal (hd_inv ht)) (hd_mm (w := w) ht))
      (hd_comp (h := fun t => s / t ^ 2) dA dφ)
    refine this.congr_deriv ?_
    simp only [iVtt]; push_cast; field_simp; ring
  hs := by
    rintro ⟨t, s⟩ hq
    have ht : t < 0 := hU _ hq
    dsimp only
    have := hd_cmul (mm w t) (hd_comp (h := fun s => s / t ^ 2) (h1 _)
      ((hasDerivAt_id' s).div_const (t ^ 2)))
    refine this.congr_deriv ?_
    simp only [iVs]; ring
  hss := by
    rintro ⟨t, s⟩ hq
    have ht : t < 0 := hU _ hq
    dsimp only
    have := hd_cmul (((1 / t ^ 2 : ℝ) : ℂ) * mm w t) (hd_comp (h := fun s => s / t ^ 2) (h2 _)
      ((hasDerivAt_id' s).div_const (t ^ 2)))
    refine this.congr_deriv ?_
    simp only [iVss]; push_cast; ring

theorem mm_im (w t : ℝ) (z : ℂ) : (mm w t * z).im = (-t) ^ w * z.im := by simp [mm]

theorem inner_eqn {t s : ℝ} (ht : t < 0)
    (hy : 0 < (g (s / t ^ 2)).im)
    (ho : profileODE w (s / t ^ 2) (g (s / t ^ 2)) (g1 (s / t ^ 2)) (g2 (s / t ^ 2)) = 0) :
    -iVtt w g g1 g2 t s + (6 * iVs w g1 t s + ((4 * s : ℝ) : ℂ) * iVss w g2 t s) =
      -I * (-iVt w g g1 t s ^ 2 + ((4 * s : ℝ) : ℂ) * iVs w g1 t s ^ 2) /
        ((iV w g t s).im : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne
  have hm : 0 < (-t) ^ w := Real.rpow_pos_of_pos (by linarith) w
  have hm' : (((-t) ^ w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hy' : ((g (s / t ^ 2)).im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [iV, mm_im]
  simp only [iVtt, iVs, iVss, iVt, iA, mm]
  unfold profileODE at ho
  obtain ⟨φ, rfl⟩ : ∃ φ, s = φ * t ^ 2 := ⟨s / t ^ 2, by field_simp [ht.ne]⟩
  rw [mul_div_cancel_right₀ φ (pow_ne_zero 2 ht.ne)] at *
  push_cast at *
  generalize (((-t) ^ w : ℝ) : ℂ) = m at *
  generalize ((g φ).im : ℂ) = y at *
  field_simp at *
  linear_combination ho

end

end

end WaveMapProof.Frame
end

section
/-! ## The exterior field in the variables `(t, |x|²)` -/

open Set Filter Topology Complex
open scoped ContDiff

namespace WaveMapProof.Frame

noncomputable section

theorem isOpen_extDom (t0 k0 : ℝ) : IsOpen (extDom t0 k0) := by
  have a : IsOpen {p : ℝ × ℝ | t0 < p.1} := isOpen_lt continuous_const continuous_fst
  have b : IsOpen {p : ℝ × ℝ | p.1 < 0} := isOpen_lt continuous_fst continuous_const
  have c : IsOpen {p : ℝ × ℝ | k0 * (-p.1) < p.2} :=
    isOpen_lt (by fun_prop) continuous_snd
  exact a.inter (b.inter c)

section
variable {U : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℂ}

theorem hd_dT {q : ℝ × ℝ} (h : DifferentiableAt ℝ W q) :
    HasDerivAt (fun t => W (t, q.2)) (fderiv ℝ W q (1, 0)) q.1 :=
  h.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))

theorem hd_dR {q : ℝ × ℝ} (h : DifferentiableAt ℝ W q) :
    HasDerivAt (fun r => W (q.1, r)) (fderiv ℝ W q (0, 1)) q.2 :=
  h.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))

theorem diffAt_of_smooth (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U) {q : ℝ × ℝ} (hq : q ∈ U) :
    DifferentiableAt ℝ W q :=
  (hW.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)

theorem smooth_dir (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun q => fderiv ℝ W q v) U :=
  (hW.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem smooth_dT (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U) : ContDiffOn ℝ ∞ (dT W) U :=
  (smooth_dir hU hW (1, 0)).congr fun _ hq => (hd_dT (diffAt_of_smooth hU hW hq)).deriv

theorem smooth_dR (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U) : ContDiffOn ℝ ∞ (dR W) U :=
  (smooth_dir hU hW (0, 1)).congr fun _ hq => (hd_dR (diffAt_of_smooth hU hW hq)).deriv

theorem has_dT (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U) {q : ℝ × ℝ} (hq : q ∈ U) :
    HasDerivAt (fun t => W (t, q.2)) (dT W q) q.1 :=
  (hd_dT (diffAt_of_smooth hU hW hq)).differentiableAt.hasDerivAt

theorem has_dR (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U) {q : ℝ × ℝ} (hq : q ∈ U) :
    HasDerivAt (fun r => W (q.1, r)) (dR W q) q.2 :=
  (hd_dR (diffAt_of_smooth hU hW hq)).differentiableAt.hasDerivAt

end

/-- From `(t, s)` to `(t, √s)`. -/
def sq2r (q : ℝ × ℝ) : ℝ × ℝ := (q.1, √q.2)

def oV (W : ℝ × ℝ → ℂ) (t s : ℝ) : ℂ := W (t, √s)
def oVt (W : ℝ × ℝ → ℂ) (t s : ℝ) : ℂ := dT W (t, √s)
def oVtt (W : ℝ × ℝ → ℂ) (t s : ℝ) : ℂ := dT (dT W) (t, √s)
def oVs (W : ℝ × ℝ → ℂ) (t s : ℝ) : ℂ := ((1 / (2 * √s) : ℝ) : ℂ) * dR W (t, √s)
def oVss (W : ℝ × ℝ → ℂ) (t s : ℝ) : ℂ :=
  ((1 / (4 * s) : ℝ) : ℂ) * dR (dR W) (t, √s) - ((1 / (4 * s * √s) : ℝ) : ℂ) * dR W (t, √s)

theorem outer_jet {U : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℂ} (hU : IsOpen U)
    (hW : ContDiffOn ℝ ∞ W U) :
    Jet2 {q | 0 < q.2 ∧ sq2r q ∈ U} (oV W) (oVt W) (oVs W) (oVtt W) (oVss W) where
  ht := fun q hq => has_dT hU hW hq.2
  htt := fun q hq => has_dT hU (smooth_dT hU hW) hq.2
  hs := by
    rintro ⟨t, s⟩ ⟨hs, hq⟩
    dsimp only at hs
    have := hd_comp (f := fun r => W (t, r)) (h := Real.sqrt) (has_dR hU hW hq)
      (Real.hasDerivAt_sqrt hs.ne')
    exact this
  hss := by
    rintro ⟨t, s⟩ ⟨hs, hq⟩
    dsimp only at hs
    have hr : 0 < √s := Real.sqrt_pos.2 hs
    have hr' : (√s : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have d1 := Real.hasDerivAt_sqrt hs.ne'
    have d2 := (hasDerivAt_const s (1:ℝ)).div (d1.const_mul 2) (by positivity)
    have d3 := hd_comp (f := fun r => dR W (t, r)) (h := Real.sqrt)
      (has_dR hU (smooth_dR hU hW) hq) d1
    refine (hd_mul (hd_ofReal d2) d3).congr_deriv ?_
    have e : (s : ℂ) = (√s : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt hs.le]
    simp only [oVss, sq2r, Pi.div_apply]
    push_cast
    rw [e]
    field_simp
    ring

theorem outer_eqn {W : ℝ × ℝ → ℂ} {t s : ℝ} (hs : 0 < s) (he : RadialEq W (t, √s)) :
    -oVtt W t s + (6 * oVs W t s + ((4 * s : ℝ) : ℂ) * oVss W t s) =
      -I * (-oVt W t s ^ 2 + ((4 * s : ℝ) : ℂ) * oVs W t s ^ 2) / ((oV W t s).im : ℂ) := by
  have hr : 0 < √s := Real.sqrt_pos.2 hs
  have hr' : (√s : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : (s : ℂ) = (√s : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt hs.le]
  unfold RadialEq at he
  simp only [oVtt, oVs, oVss, oVt, oV] at *
  push_cast at *
  rw [e]
  have e1 : -(dT (dT W) (t, √s)) + (6 * (1 / (2 * (√s : ℂ)) * dR W (t, √s)) +
      4 * (√s : ℂ) ^ 2 * (1 / (4 * (√s : ℂ) ^ 2) * dR (dR W) (t, √s) -
        1 / (4 * (√s : ℂ) ^ 2 * √s) * dR W (t, √s))) =
      -dT (dT W) (t, √s) + dR (dR W) (t, √s) + 2 / (√s : ℂ) * dR W (t, √s) := by
    field_simp; ring
  have e2 : 4 * (√s : ℂ) ^ 2 * (1 / (2 * (√s : ℂ)) * dR W (t, √s)) ^ 2 = dR W (t, √s) ^ 2 := by
    field_simp; ring
  rw [e1, e2, he]

end

end WaveMapProof.Frame
end

end
