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

public import FunctionFieldKernel.Semilocal.Dense
public import FunctionFieldKernel.Semilocal.Ab
public import FunctionFieldKernel.Semilocal.Crit
public import FunctionFieldKernel.Metaplectic.Margulis
public import FunctionFieldKernel.Group.Concrete

/-!
# The semilocal congruence subgroup property
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Semilocal.Dn

open KernelCore Inputs
open KernelCore.Approx (resc rescG inv_scale)
open Semilocal Semilocal.Env

noncomputable section

/-- The identification of `G(k)` with `E.S`, compatible with the filtrations. -/
structure Link (Z : Setup) where
  E : Env Z.k
  mem_V : ∀ v, v ∈ E.V ↔ Z.Ram v
  f : Z.G →* E.U
  inj : Function.Injective f
  mem : ∀ g, f g ∈ E.S
  surj : ∀ u ∈ E.S, ∃ g, f g = u
  deep : ∀ d, ∃ r, ∀ g, f g ∈ E.F r → DeepOn Z E.V d g
  shallow : ∀ r, ∃ d, ∀ g, DeepOn Z E.V d g → f g ∈ E.F r

section
variable (Z : Setup) {n : Z.k} (E : Env Z.k) (hc : n ≠ 0)
  (ha : E.X.a = n ^ 2 * Z.a) (hb : E.X.b = n ^ 2 * Z.b)

/-- `G(k)` in the rescaled coordinates. -/
def back : Z.G →* E.X.G := rescG _ (inv_scale hc ha) (inv_scale hc hb)

theorem fwd_back (g : Z.G) : rescG _ ha hb (back Z E hc ha hb g) = g :=
  SL1.ext (KernelCore.Approx.resc_resc hc ha hb g.val)

theorem back_fwd (x : E.X.G) : back Z E hc ha hb (rescG _ ha hb x) = x := by
  refine SL1.ext ?_
  change resc n⁻¹ (inv_scale hc ha) (inv_scale hc hb) (resc n ha hb x.val) = x.val
  ext <;> simp [resc] <;> field_simp

/-- The link through a rescaling with integral structure constants. -/
def mkLink (hV : ∀ v, v ∈ E.V ↔ Z.Ram v) (hi : KernelCore.Approx.Itg n) : Link Z where
  E := E
  mem_V := hV
  f := E.inc.comp (back Z E hc ha hb)
  inj g h e := by
    rw [← fwd_back Z E hc ha hb g, ← fwd_back Z E hc ha hb h,
      SL1.ext (x := back Z E hc ha hb g) (y := back Z E hc ha hb h) (congrArg Units.val e)]
  mem g := (back Z E hc ha hb g).norm_eq
  surj u hu := ⟨rescG _ ha hb (out u), by
    rw [MonoidHom.comp_apply, back_fwd, inc_out hu]⟩
  deep d := (exists_rad_deep Z E hi ha hb d).imp fun r hr g hg =>
    fwd_back Z E hc ha hb g ▸ hr (back Z E hc ha hb g) hg
  shallow := exists_deep_rad Z E hc hi ha hb

end

theorem mem_gammaW_ram {Z : Setup} (hO : OrderApi Z) (g : Z.G) : g ∈ Z.GammaW {v | ¬ Z.Ram v} :=
  KernelCore.Group.mem_gammaW_iff.2 fun v hv => KernelCore.Group.inK_zero.2
    ((hO.ram_mem v (not_not.1 (not_or.1 hv).2) _).2 (by simp [VDeep, (Z.toLoc v g).norm_eq]))

/-- Characters of `E.F r` vanishing on a dense subgroup are trivial. -/
theorem Link.no_char {Z : Setup} (L : Link Z) (hA : SemiAb Z) {N : Subgroup L.E.U} {r : ℕ}
    (hd : ∀ g ∈ L.E.F r, ∀ e : ℕ, ∃ n ∈ N, n⁻¹ * g ∈ L.E.F e) (q : ℕ) (hq : q.Prime)
    (φ : L.E.U → ZMod q) (hφ : ∀ g ∈ L.E.F r, ∀ h ∈ L.E.F r, φ (g * h) = φ g + φ h)
    (hN : ∀ n ∈ N, n ∈ L.E.F r → φ n = 0) : ∀ g ∈ L.E.F r, φ g = 0 := by
  obtain ⟨d, hd'⟩ := L.shallow r
  obtain ⟨d', h0⟩ := hA L.E.V (fun v => (L.mem_V v).2) d q hq (fun g => φ (L.f g))
    fun g h hg hh => by rw [map_mul]; exact hφ _ (hd' g hg) _ (hd' h hh)
  obtain ⟨e, he⟩ := L.deep d'
  intro g hg
  obtain ⟨n, hn, hng⟩ := hd g hg (max r e)
  have h1 : n⁻¹ * g ∈ L.E.F r := Env.F_anti (le_max_left r e) hng
  have h2 : n ∈ L.E.F r := by simpa using mul_mem hg (inv_mem h1)
  obtain ⟨x, hx⟩ := L.surj _ h1.2
  have h3 : φ (n⁻¹ * g) = 0 := hx ▸ h0 x (he x (hx ▸ Env.F_anti (le_max_right r e) hng))
  have h4 := hφ n h2 _ h1
  rwa [mul_inv_cancel_left, hN n hn h2, h3, add_zero] at h4

/-- The reduction along a link. -/
theorem Link.full {Z : Setup} (L : Link Z) (hB : Bg Z)
    (hA : SemiAb Z) : SemiFull Z := by
  classical
  intro N hN hfin
  let f : Z.GammaW {v | ¬ Z.Ram v} →* L.E.U := L.f.comp (Subgroup.subtype _)
  have hinj : Function.Injective f := L.inj.comp Subtype.val_injective
  have hsurj : ∀ u ∈ L.E.S, ∃ g, f g = u := fun u hu =>
    let ⟨g, hg⟩ := L.surj u hu; ⟨⟨g, mem_gammaW_ram hB.ord g⟩, hg⟩
  have hS : (⊤ : Subgroup _).map f = L.E.S := by
    ext u
    exact ⟨fun ⟨g, _, e⟩ => e ▸ L.mem g, fun hu => let ⟨g, e⟩ := hsurj u hu; ⟨g, trivial, e⟩⟩
  have hle : N.map f ≤ L.E.S := hS ▸ Subgroup.map_mono le_top
  have hnorm : ∀ g ∈ L.E.S, ∀ n ∈ N.map f, g * n * g⁻¹ ∈ N.map f := by
    rintro g hg _ ⟨n, hn, rfl⟩
    obtain ⟨g, rfl⟩ := hsurj g hg
    exact ⟨g * n * g⁻¹, hN.conj_mem n hn g, by simp⟩
  have hidx : (N.map f).relIndex L.E.S ≠ 0 := by
    rw [← hS, Subgroup.relIndex_map_map_of_injective _ _ hinj, Subgroup.relIndex_top_right]
    exact hfin.index_ne_zero
  obtain ⟨r, hr⟩ := exists_dense (E := L.E) hnorm hidx
  have hF := Cr.Hyp.le_of_crit Margulis.margulis (E := L.E) ⟨hle, hnorm, hidx, hr⟩ (L.no_char hA hr)
  obtain ⟨d, hd⟩ := L.shallow r
  have hI := KernelCore.Group.prod_pow_ne_bot L.E.V fun _ => d
  refine ⟨KernelCore.Group.levOut _ hI, fun g hg => ?_⟩
  refine (Subgroup.mem_map_iff_mem hinj).1 (hF (hd g fun v hv => ?_))
  have hvW : v ∉ (Z.S : Set (Place Z.k)) ∪ {v | ¬ Z.Ram v} := fun h => h.elim
    (fun h => hB.red.2.2 v h ((L.mem_V v).1 hv)) fun h => h ((L.mem_V v).1 hv)
  have := (KernelCore.Group.mem_congW_iff (KernelCore.Group.levOut _ hI).2.1).1 hg v hvW
  rwa [← KernelCore.Group.ordI_eq v (KernelCore.Group.levOut _ hI).2.1, KernelCore.Group.ordI_levOut hI hvW,
    KernelCore.Group.ordI_prod, ite_eq_left hv] at this

/-- **The semilocal congruence subgroup property.** -/
theorem semi (Z : Setup) (hB : Bg Z) : Semi Z := by
  obtain ⟨n, X, ⟨hc, hi⟩, ha, hb⟩ := KernelCore.Approx.exists_ctx Z.toAlg
  have hR : {v : Place Z.k | Z.Ram v}.Finite := hB.ord.finite_ram
  have hV : ∀ v, v ∈ hR.toFinset ↔ Z.Ram v := fun v => hR.mem_toFinset
  exact ⟨semiAb Z hB, (mkLink Z (mkEnv Z hB X ha hb hR.toFinset fun v => (hV v).2) hc ha hb hV
    hi).full hB (semiAb Z hB)⟩

end

end Semilocal.Dn
