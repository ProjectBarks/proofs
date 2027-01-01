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

public import FunctionFieldKernel.Semilocal.Inv
public import FunctionFieldKernel.Inputs.Defs

/-!
# The abelian semilocal congruence subgroup property
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Semilocal

open KernelCore 
open KernelCore.Algebra (Q sc coord ofCoord qinv emb qemb Bd pi)
open KernelCore.Approx (pure bil sqn cj Ctx nv resc rescG inv_scale map_scale)
open KernelCore.Approx.Ctx (At)
open scoped commutatorElement

noncomputable section

/-! ### Characters on `E.F r` -/

section Char
variable {G A : Type} [Group G] [AddCommGroup A] {H : Subgroup G} {φ : G → A}

/-- The kernel of a character of `H`. -/
def kerOn (H : Subgroup G) (φ : G → A) (h : ∀ g ∈ H, ∀ g' ∈ H, φ (g * g') = φ g + φ g') :
    Subgroup G where
  carrier := {g | g ∈ H ∧ φ g = 0}
  one_mem' := ⟨one_mem _, by simpa using h 1 (one_mem _) 1 (one_mem _)⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [h a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have := h a ha.1 _ (inv_mem ha.1)
    rw [mul_inv_cancel, ha.2, zero_add] at this
    rw [← this]; simpa using h 1 (one_mem _) 1 (one_mem _)⟩

theorem der_le_kerOn (h : ∀ g ∈ H, ∀ g' ∈ H, φ (g * g') = φ g + φ g') : ⁅H, H⁆ ≤ kerOn H φ h :=
  Subgroup.commutator_le.2 fun a ha b hb => by
    have hab := mul_mem ha hb
    have haba := mul_mem hab (inv_mem ha)
    refine ⟨mul_mem haba (inv_mem hb), ?_⟩
    have h1 := h a ha _ (inv_mem ha)
    have h2 := h b hb _ (inv_mem hb)
    have h0 : φ 1 = 0 := by simpa using h 1 (one_mem _) 1 (one_mem _)
    rw [mul_inv_cancel, h0] at h1 h2
    rw [commutatorElement_def, h _ haba _ (inv_mem hb), h _ hab _ (inv_mem ha), h _ ha _ hb]
    rw [show φ a + φ b + φ a⁻¹ + φ b⁻¹ = (φ a + φ a⁻¹) + (φ b + φ b⁻¹) by abel, ← h1, ← h2,
      add_zero]

theorem nrm_der {A' : Subgroup G} (h : Nrm A' H) : Nrm A' ⁅H, H⁆ := fun a ha n hn => by
  have hle : H.map (MulAut.conj a).toMonoidHom ≤ H := by
    rintro _ ⟨g, hg, rfl⟩; exact h a ha g hg
  have := Subgroup.mem_map_of_mem (MulAut.conj a).toMonoidHom hn
  rw [Subgroup.map_commutator] at this
  exact Subgroup.commutator_mono hle hle this

end Char

variable {k : Type} [Field k] [FFld k] [RatF k]

namespace Env
variable {E : Env k}

/-- `SL₁` inside `Dˣ`. -/
def inc (E : Env k) : E.X.G →* E.U where
  toFun g := ⟨g.val, star g.val, by rw [KernelCore.Algebra.mul_star_self, g.norm_eq]; rfl,
    by rw [star_mul_self, g.norm_eq, map_one]⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp] theorem val_inc (g : E.X.G) : (E.inc g : E.D) = g.val := rfl

open Classical in
/-- The inverse of `inc`. -/
def out (u : E.U) : E.X.G := if h : nrd (u : E.D) = 1 then ⟨u, h⟩ else 1

theorem out_inc (g : E.X.G) : out (inc E g) = g := by rw [out, dite_eq_left (by exact g.norm_eq)]; rfl

theorem inc_out {u : E.U} (h : u ∈ E.S) : inc E (out u) = u := by
  rw [out, dite_eq_left (mem_S.1 h)]; exact Units.ext rfl

theorem exists_vanish {A : Type} [AddCommGroup A] {r : ℕ} (φ : E.X.G → A)
    (h : ∀ g g', inc E g ∈ E.F r → inc E g' ∈ E.F r → φ (g * g') = φ g + φ g') :
    ∃ s, ∀ g, inc E g ∈ E.F s → φ g = 0 := by
  have h' : ∀ g ∈ E.F r, ∀ g' ∈ E.F r, φ (out (g * g')) = φ (out g) + φ (out g') :=
    fun g hg g' hg' => by
      rw [← inc_out hg.2, ← inc_out hg'.2] at *
      simpa only [← map_mul, out_inc] using h _ _ hg hg'
  have hA : E.Ab ⁅E.F r, E.F r⁆ r 1 :=
    ⟨⟨one_pos, fun s hs t ht => by
      rw [pow_one]; exact Subgroup.commutator_mem_commutator hs ht⟩,
      nrm_der fun a ha g hg => conj_mem_F (H_anti (Nat.zero_le r) ha) hg,
      fun g hg g' hg' => Subgroup.commutator_mem_commutator hg hg'⟩
  obtain ⟨s, hs⟩ := hA.exists_le
  refine ⟨s, fun g hg => ?_⟩
  have : φ (out (E.inc g)) = 0 := (der_le_kerOn (φ := fun u => φ (out u)) h' (hs hg)).2
  rwa [out_inc] at this

end Env

/-! ### Comparison of filtrations -/

theorem exists_rad_deep (Z : Setup) {n : Z.k} (E : Env Z.k) (hi : KernelCore.Approx.Itg n) (ha : E.X.a = (n : Z.k) ^ 2 * Z.a)
    (hb : E.X.b = (n : Z.k) ^ 2 * Z.b) (m : ℕ) :
    ∃ r, ∀ g, E.inc g ∈ E.F r → Inputs.DeepOn Z E.V m (rescG _ ha hb g) := by
  choose d hd using fun v => KernelCore.Approx.exists_inK Z hi ha hb v m
  obtain ⟨r, hr⟩ := Env.exists_rad_le (E := E) (fun v => ‖pi v‖ ^ d v) fun v _ =>
    pow_pos (KernelCore.Algebra.norm_pi_pos v) _
  refine ⟨r, fun g hg v hv => ?_⟩
  have h1 : At v (‖pi v‖ ^ d v) (g.val - 1) := (Env.mem_H.1 hg.1 v hv).mono (hr v hv)
  have := hd v (E.X.toLoc v g) (Ctx.toLoc_mem_K.2
    ⟨Env.at_one_of (E := E) (Ctx.pow_pi_le_one v _) h1, h1⟩)
  rwa [show Z.toLoc v (rescG _ ha hb g) =
    rescG _ (map_scale _ ha) (map_scale _ hb) (E.X.toLoc v g) from SL1.ext (by
      change (⟨_, emb v ((n : Z.k) * _), emb v ((n : Z.k) * _), emb v ((n : Z.k) ^ 2 * _)⟩ :
        Z.Dv v) = ⟨_, (emb v n) * emb v _, (emb v n) * emb v _, (emb v n) ^ 2 * emb v _⟩
      simp only [map_mul, map_pow]; rfl)]

theorem bd_resc_le {F : Type} [NormedField F] [IsUltrametricDist F] {a b a' b' c : F} (hc : 1 ≤ ‖c‖)
    (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) {t : ℝ} {x : Q F a' b'} (hx : Bd t x) :
    Bd (‖c‖ ^ 2 * t) (resc c ha hb x) := by
  obtain ⟨h0, h1, h2, h3⟩ := KernelCore.Algebra.bd_iff.1 hx
  have t0 : 0 ≤ t := (norm_nonneg _).trans h0
  have c2 : ‖c‖ ≤ ‖c‖ ^ 2 := le_self_pow₀ hc two_ne_zero
  have m : ∀ {u w : F}, ‖u‖ ≤ ‖c‖ ^ 2 → ‖w‖ ≤ t → ‖u * w‖ ≤ ‖c‖ ^ 2 * t := fun hu hw =>
    KernelCore.Algebra.nmul_le hu hw
  exact KernelCore.Algebra.bd_iff.2 ⟨h0.trans (le_mul_of_one_le_left t0 (hc.trans c2)),
    m c2 h1, m c2 h2, m (norm_pow c 2).le h3⟩

theorem exists_deep_rad (Z : Setup) {n : Z.k} (E : Env Z.k) (hc : n ≠ 0) (hi : KernelCore.Approx.Itg n) (ha : E.X.a = (n : Z.k) ^ 2 * Z.a)
    (hb : E.X.b = (n : Z.k) ^ 2 * Z.b) (s : ℕ) :
    ∃ d, ∀ g, Inputs.DeepOn Z E.V d g →
      E.inc (rescG _ (inv_scale hc ha) (inv_scale hc hb) g) ∈ E.F s := by
  have key : ∀ v ∈ E.V, ∃ d, ∀ d', d ≤ d' → ∀ g : Z.G, Z.InK v d' (Z.toLoc v g) →
      At v (E.rad s v) ((rescG _ (inv_scale hc ha) (inv_scale hc hb) g).val - 1) := by
    intro v _
    obtain ⟨C, hC, h⟩ := ((KernelCore.Algebra.isOrder_iff.1 Z.isOrder).toIsLat.isLat_comp v).bdd
    have hcv : (emb v n) ≠ 0 := (map_ne_zero _).2 hc
    have hc1 : 1 ≤ ‖(emb v n)⁻¹‖ := by
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 hcv)).2 (hi v)
    have hc0 : 0 < ‖(emb v n)⁻¹‖ ^ 2 := pow_pos (one_pos.trans_le hc1) 2
    obtain ⟨d, hd⟩ := KernelCore.Approx.exists_pow_pi_le v
      (div_pos (Env.rad_pos (E := E) s v) (mul_pos hc0 hC))
    refine ⟨d, fun d' hd' g hg => ?_⟩
    obtain ⟨y, hy, e⟩ := KernelCore.Algebra.mem_scale.1 (KernelCore.Algebra.deep_anti hd'
      ((KernelCore.Approx.inK_iff_deep Z).1 hg))
    have hy' := (h y hy).smul (pi v ^ d)
    rw [e, norm_pow] at hy'
    have := bd_resc_le hc1 (inv_scale hcv (map_scale (emb v) ha))
      (inv_scale hcv (map_scale (emb v) hb)) hy'
    rw [map_sub, map_one] at this
    change Bd _ (qmap (emb v) _)
    rw [map_sub, map_one, show qmap (emb v) (rescG _ (inv_scale hc ha) (inv_scale hc hb) g).val =
      resc _ (inv_scale hcv (map_scale (emb v) ha)) (inv_scale hcv (map_scale (emb v) hb))
        (Z.toLoc v g).val by
      change (⟨_, emb v ((n : Z.k)⁻¹ * _), emb v ((n : Z.k)⁻¹ * _),
        emb v ((n : Z.k)⁻¹ ^ 2 * _)⟩ : E.X.Dv v) = ⟨_, (emb v n)⁻¹ * emb v _,
        (emb v n)⁻¹ * emb v _, (emb v n)⁻¹ ^ 2 * emb v _⟩
      simp only [map_mul, map_pow, map_inv₀]; rfl]
    refine this.mono ?_
    rw [le_div_iff₀ (mul_pos hc0 hC)] at hd
    linarith
  obtain ⟨d, hd⟩ := KernelCore.Approx.exists_common E.V
    (fun v d => ∀ d', d ≤ d' → ∀ g : Z.G, Z.InK v d' (Z.toLoc v g) →
      At v (E.rad s v) ((rescG _ (inv_scale hc ha) (inv_scale hc hb) g).val - 1))
    (fun v a b hab h d' hd' => h d' (hab.trans hd')) key
  exact ⟨d, fun g hg => ⟨Env.mem_H.2 fun v hv => hd v hv d le_rfl g (hg v hv),
    (rescG _ (inv_scale hc ha) (inv_scale hc hb) g).norm_eq⟩⟩

/-- The setting attached to `Z` through a rescaling. -/
def mkEnv (Z : Setup) (hB : Inputs.Bg Z) {n : Z.k} (X : Ctx Z.k) (ha : X.a = n ^ 2 * Z.a)
    (hb : X.b = n ^ 2 * Z.b) (V : Finset (Place Z.k)) (hV : ∀ v, Z.Ram v → v ∈ V) : Env Z.k :=
  have ha0 : Z.a ≠ 0 := fun h => X.a_ne (by rw [ha, h, mul_zero])
  have hb0 : Z.b ≠ 0 := fun h => X.b_ne (by rw [hb, h, mul_zero])
  ⟨X, V, fun v hv => KernelCore.Approx.splits_scale (map_scale _ ha)
    (map_scale _ hb) (KernelCore.Approx.splits_of_aniso ((map_ne_zero _).2 ha0)
      ((map_ne_zero _).2 hb0) fun h => hv (hV v h)),
    KernelCore.Approx.splits_scale (map_scale _ ha)
    (map_scale _ hb) (KernelCore.Approx.splits_of_aniso ((map_ne_zero _).2 ha0)
      ((map_ne_zero _).2 hb0) hB.red.1), hB.norms.binorm⟩

theorem semiAb_of (Z : Setup) {n : Z.k} (E : Env Z.k) (hc : n ≠ 0) (hi : KernelCore.Approx.Itg n)
    (ha : E.X.a = n ^ 2 * Z.a) (hb : E.X.b = n ^ 2 * Z.b) (m q : ℕ) (φ : Z.G → ZMod q)
    (hφ : ∀ g h, Inputs.DeepOn Z E.V m g → Inputs.DeepOn Z E.V m h →
      φ (g * h) = φ g + φ h) : ∃ d, ∀ g, Inputs.DeepOn Z E.V d g → φ g = 0 := by
  obtain ⟨r, hr⟩ := exists_rad_deep Z E hi ha hb m
  obtain ⟨s, hs⟩ := Env.exists_vanish (E := E) (r := r) (fun g => φ (rescG _ ha hb g))
    fun g g' hg hg' => by rw [map_mul]; exact hφ _ _ (hr g hg) (hr g' hg')
  obtain ⟨d, hd⟩ := exists_deep_rad Z E hc hi ha hb s
  refine ⟨d, fun g hg => ?_⟩
  have := hs _ (hd g hg)
  rwa [show rescG _ ha hb (rescG _ (inv_scale hc ha) (inv_scale hc hb) g) = g from
    SL1.ext (KernelCore.Approx.resc_resc hc ha hb _)] at this

/-- **The abelian semilocal congruence subgroup property.** -/
theorem semiAb (Z : Setup) (hB : Inputs.Bg Z) : Inputs.SemiAb Z := by
  intro V hV m q _ φ hφ
  obtain ⟨n, X, ⟨hc, hi⟩, ha, hb⟩ := KernelCore.Approx.exists_ctx Z.toAlg
  exact semiAb_of Z (mkEnv Z hB X ha hb V hV) hc hi ha hb m q φ hφ

end

end Semilocal
