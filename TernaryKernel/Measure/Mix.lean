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

public import TernaryKernel.Measure.Hilb

/-! # Decay of kernels on the lattice -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace ShellLib.Sh

noncomputable section

open MeasureTheory Filter Topology Finset ShellLib.Dc TernaryKernel

/-- The trivial representation. -/
def trivF (Γ : Type) [Group Γ] : Fib Γ Unit where
  act := 1
  inv _ _ _ := rfl

theorem dot_unit (u v : Unit → ℝ) : dot u v = u () * v () := by simp [dot]

/-- A nonnegative bump, right invariant under `SL₃(ℤ_v)`. -/
structure Bump (v : Place) where
  a : Gv v → ℝ
  cc : Cc a
  nonneg : ∀ x, 0 ≤ a x
  inv : ∀ u ∈ cong (loc v) 0, ∀ x, a (x * u) = a x
  pos : 0 < ∫ x, a x ∂haar

/-- The decay rate. -/
def rate (v : Place) (J : ℕ) : ℝ := √((v.prime : ℝ) ^ J)

theorem rate_pos (v : Place) (J : ℕ) : 0 < rate v J :=
  Real.sqrt_pos.2 (pow_pos (by exact_mod_cast (loc v).prime.pos) _)

namespace Lat

variable {v : Place} {Γ : Type} [Group Γ] (Λ : Lat (Gv v) Γ) (b : Bump v)

/-- The support of the kernel. -/
def suppF (J : ℕ) : Finset Γ := (Λ.exists_supp b.cc (dil (loc v) J)).choose

theorem suppF_spec (J : ℕ) : ∀ γ, γ ∉ Λ.suppF b J →
    ∀ x, b.a x * b.a ((Λ.ι γ)⁻¹ * x * dil (loc v) J) = 0 :=
  (Λ.exists_supp b.cc (dil (loc v) J)).choose_spec

/-- The kernel on the lattice. -/
def kk (J : ℕ) (γ : Γ) : ℝ := ker b.a (dil (loc v) J) (Λ.ι γ)

theorem kk_supp (J : ℕ) {γ : Γ} (hγ : γ ∉ Λ.suppF b J) : Λ.kk b J γ = 0 := by
  simp [kk, ker, Λ.suppF_spec b J γ hγ]

section
variable {Λ b} {Q : Type} [Fintype Q] {F : Fib Γ Q}

/-- Sections with values in an invariant subspace. -/
def secW (Λ : Lat (Gv v) Γ) (F : Fib Γ Q) (W : Submodule ℝ (Q → ℝ)) :
    Submodule ℝ (Λ.sec F) where
  carrier := {f | ∀ x, f.1 x ∈ W}
  add_mem' hf hg x := W.add_mem (hf x) (hg x)
  zero_mem' _ := W.zero_mem
  smul_mem' c _ hf x := W.smul_mem c (hf x)

theorem psec_mem {W : Submodule ℝ (Q → ℝ)} (hW : ∀ γ, ∀ u ∈ W, F.act γ u ∈ W) {c : Q → ℝ}
    (hc : c ∈ W) {a : Gv v → ℝ} (ha : Cc a) : Λ.psec F c ha ∈ secW Λ F W := fun x ↦ by
  obtain ⟨T, hT⟩ := exists_fin_at (Λ := Λ) ha x
  change Λ.pfun F c a x ∈ W
  rw [pfun_eq hT]
  exact W.sum_mem fun γ _ ↦ W.smul_mem _ (hW γ c hc)

theorem shift_psec (c : Q → ℝ) {u : Gv v} (hu : u ∈ cong (loc v) 0) :
    shift u (Λ.psec F c b.cc) = Λ.psec F c b.cc := by
  refine Subtype.ext (funext fun x ↦ ?_)
  change Λ.pfun F c b.a (x * u) = Λ.pfun F c b.a x
  simp only [pfun, ← mul_assoc, b.inv u hu]

/-- **Decay on the lattice.** -/
theorem decay_sum {W : Submodule ℝ (Q → ℝ)} (hW : ∀ γ, ∀ u ∈ W, F.act γ u ∈ W)
    (hP : Rigid F (· ∈ W)) {c c' : Q → ℝ} (hc : c ∈ W) (hc' : c' ∈ W) (J : ℕ) :
    |∑ γ ∈ Λ.suppF b J, dot c (F.act γ c') * Λ.kk b J γ| ≤
      (dot c' c' + dot c c) * (∫ y, b.a y * Λ.per b.a y ∂haar) / rate v J := by
  let S : Sub Λ F := ⟨secW Λ F W, fun g x hx y ↦ hx (y * g)⟩
  have hG : GapOn S.rho (loc v) := S.gapOn (fun f hf ↦ hf) (exists_gap (Λ := Λ) hP)
  let f := S.pack _ (psec_mem hW hc b.cc) ⟨0, fun u hu ↦ shift_psec c hu⟩
  let h := S.pack _ (psec_mem hW hc' b.cc) ⟨0, fun u hu ↦ shift_psec c' hu⟩
  have hd := S.decay hG J h f (fun u hu ↦ shift_psec c' hu) fun u hu ↦ shift_psec c hu
  unfold kk
  rw [← sip_psec_shift c c' b.cc _ (Λ.suppF_spec b J)]
  refine hd.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [add_mul]
  exact add_le_add (sip_psec_le c' b.cc b.nonneg) (sip_psec_le c b.cc b.nonneg)

end

/-- The constant section `1`. -/
def one : Λ.sec (trivF Γ) := ⟨fun _ _ ↦ 1, continuous_const, fun _ _ ↦ rfl⟩

theorem sip_unit (f h : Λ.sec (trivF Γ)) : sip f h = Λ.I fun x ↦ f.1 x () * h.1 x () := by
  simp only [sip, dot_unit]

theorem cont_unit (f : Λ.sec (trivF Γ)) : Continuous fun x ↦ f.1 x () :=
  (continuous_apply ()).comp (sec_cont f)

theorem exists_gap_triv : ∃ (K : Set (Gv v)) (C : ℝ), IsCompact K ∧
    ∀ (f : Λ.sec (trivF Γ)) (ε : ℝ), sip f Λ.one = 0 → (∀ g ∈ K, (rep Λ _).dsp g f ≤ ε) →
      (rep Λ _).n2 f ≤ C * ε := by
  classical
  refine exists_gap' _ {1} one_pos fun f hf x ↦ ?_
  rw [one_mul]
  have hc := Λ.cont_unit f
  have e : (fun y ↦ wd (trivF Γ) {1} (f.1 x) (f.1 y)) = fun y ↦
      (f.1 y () * f.1 y () - 2 * f.1 x () * f.1 y ()) + f.1 x () * f.1 x () := funext fun y ↦ by
    simp only [wd, sum_singleton, Fib.act_one, d2, dot_unit, Pi.sub_apply]; ring
  have c1 : Continuous fun y ↦ 2 * f.1 x () * f.1 y () := continuous_const.mul hc
  rw [sip_unit] at hf ⊢
  simp only [one, mul_one] at hf
  rw [e, Λ.I_add (f := fun y ↦ f.1 y () * f.1 y () - 2 * f.1 x () * f.1 y ())
    ((hc.mul hc).sub c1) continuous_const,
    Λ.I_sub (f := fun y ↦ f.1 y () * f.1 y ()) (hc.mul hc) c1, I_cmul, hf, I_const]
  have := mul_nonneg (mul_self_nonneg (f.1 x ())) Λ.vol_pos.le
  linarith

/-- The total mass of the kernel. -/
def tot (J : ℕ) : ℝ := ∑ γ ∈ Λ.suppF b J, Λ.kk b J γ

theorem tot_err (J : ℕ) :
    |Λ.tot b J - (∫ x, b.a x ∂haar) ^ 2 / Λ.I (fun _ ↦ 1)| ≤
      2 * (∫ y, b.a y * Λ.per b.a y ∂haar) / rate v J := by
  let R := rep Λ (trivF Γ)
  let f := Λ.psec (trivF Γ) (fun _ ↦ 1) b.cc
  set A := ∫ x, b.a x ∂haar with hAdef
  set V := Λ.I fun _ ↦ 1 with hVdef
  have hV : 0 < V := Λ.vol_pos
  have h11 : R.ip Λ.one Λ.one = V := by
    change sip _ _ = _; rw [sip_unit]; simp [one, V]
  have hf1 : R.ip f Λ.one = A := by
    change sip _ _ = _; rw [sip_psec]; simp [dot_unit, one, A]
  have hfix : ∀ g, R.act g Λ.one = Λ.one := fun _ ↦ rfl
  let W : Submodule ℝ (Λ.sec (trivF Γ)) := LinearMap.ker (R.ip.flip Λ.one)
  have hW : ∀ g, ∀ x ∈ W, R.act g x ∈ W := fun g x hx ↦ by
    change R.ip (R.act g x) Λ.one = 0
    rw [← hfix g, R.inv]; exact hx
  let t := A / V
  have ht : t * V = A := div_mul_cancel₀ _ hV.ne'
  let f0 : W := ⟨f - t • Λ.one, by
    change R.ip (f - t • Λ.one) Λ.one = 0
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hf1, h11, smul_eq_mul, ht,
      sub_self]⟩
  have hsplit : ∀ g, R.ip f (R.act g f) = A ^ 2 / V + R.ip f0.1 (R.act g f0.1) := fun g ↦ by
    have e : f = f0.1 + t • Λ.one := (sub_add_cancel _ _).symm
    have h0 : R.ip f0.1 Λ.one = 0 := f0.2
    have h0' : R.ip (R.act g f0.1) Λ.one = 0 := hW g _ f0.2
    conv_lhs => rw [e]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfix,
      h0, h11, R.symm Λ.one (R.act g f0.1), h0']
    rw [← ht]; field_simp; ring
  have hsm : ∀ u ∈ cong (loc v) 0, shift u f0.1 = f0.1 := fun u hu ↦ by
    change shift u (f - t • Λ.one) = f - t • Λ.one
    rw [map_sub, map_smul, shift_psec _ hu]; rfl
  let S : Sub Λ (trivF Γ) := ⟨W, hW⟩
  have hG : GapOn S.rho (loc v) := S.gapOn (P := fun f ↦ sip f Λ.one = 0) (fun f hf ↦ hf)
    Λ.exists_gap_triv
  let x := S.pack f0.1 f0.2 ⟨0, hsm⟩
  have hd := S.decay hG J x x hsm hsm
  have e : Λ.tot b J = A ^ 2 / V + R.ip f0.1 (R.act (dil (loc v) J) f0.1) := by
    refine Eq.trans ?_ (hsplit _)
    change _ = sip _ (shift _ _)
    rw [sip_psec_shift _ _ b.cc _ (Λ.suppF_spec b J)]
    simp [dot_unit, trivF, tot, kk]
  rw [e, add_sub_cancel_left]
  refine hd.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have h1 := hsplit 1
  rw [R.act_one, R.act_one] at h1
  have h2 : R.ip f f ≤ _ := sip_psec_le (Λ := Λ) (F := trivF Γ) (fun _ ↦ 1) b.cc b.nonneg
  rw [dot_unit] at h2
  have h3 : 0 ≤ A ^ 2 / V := by positivity
  change R.ip f0.1 f0.1 + R.ip f0.1 f0.1 ≤ _
  linarith

end Lat

end

end ShellLib.Sh
