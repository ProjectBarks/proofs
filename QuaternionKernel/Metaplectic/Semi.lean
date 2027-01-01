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

public import QuaternionKernel.Metaplectic.Dense
public import QuaternionKernel.Inputs.Defs2
public import QuaternionKernel.Group.Concrete

/-!
# Reduction of `SemiFull` to `SemiCore`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open QuaternionKernel NumberField Inputs
open QuaternionKernel.Algebra (Q Bd bd_iff emb pi norm_pi_pos)
open QuaternionKernel.Approx.Ctx (At)
open Semilocal (Env)


namespace Metaplectic

noncomputable section

namespace Sem

open QuaternionKernel.Approx

/-- The identification of `G(k)` with `E.S`, compatible with the filtrations. -/
structure Link (Z : Setup) where
  E : Env Z.k
  mem_V : ∀ v, v ∈ E.V ↔ Z.Ram v
  aniso : ∀ v ∈ E.V, Aniso (emb v E.X.a) (emb v E.X.b)
  f : Z.G →* E.U
  inj : Function.Injective f
  mem : ∀ g, f g ∈ E.S
  surj : ∀ u ∈ E.S, ∃ g, f g = u
  deep : ∀ d, ∃ r, ∀ g, f g ∈ E.F r → DeepOn Z E.V d g
  shallow : ∀ r, ∃ d, ∀ g, DeepOn Z E.V d g → f g ∈ E.F r

theorem aniso_scale {F : Type} [Field F] {a b a' b' c : F} (hc : c ≠ 0)
    (ha : a' = c ^ 2 * a) (hb : b' = c ^ 2 * b) (h : Aniso a b) : Aniso a' b' :=
  fun x hx => Classical.byContradiction fun h0 => resc_ne_zero hc ha hb h0 (h _ ((nrd_resc ha hb x).trans hx))

section Cmp

variable (Z : Setup) {n : ℕ} {X : Ctx Z.k} (ha : X.a = (n : Z.k) ^ 2 * Z.a)
  (hb : X.b = (n : Z.k) ^ 2 * Z.b)

theorem loc_resc (v : Place Z.k) (x : X.G) :
    rescG _ (map_scale (emb v) ha) (map_scale _ hb) (X.toLoc v x) =
      Z.toLoc v (rescG _ ha hb x) :=
  SL1.ext (by
    change (⟨_, (n : Kv v) * emb v _, (n : Kv v) * emb v _,
      (n : Kv v) ^ 2 * emb v _⟩ : Z.Dv v) = ⟨_, emb v ((n : Z.k) * _),
      emb v ((n : Z.k) * _), emb v ((n : Z.k) ^ 2 * _)⟩
    simp only [map_mul, map_pow, map_natCast]; rfl)

/-- Deep elements of `X.G` are deep in `G(k)`. -/
theorem exists_at_inK (v : Place Z.k) (d : ℕ) :
    ∃ t > 0, ∀ x : X.G, At v t (x.val - 1) → Z.InK v d (Z.toLoc v (rescG _ ha hb x)) := by
  obtain ⟨d', hd'⟩ := exists_inK Z ha hb v d
  refine ⟨_, pow_pos (norm_pi_pos v) d', fun x hx => ?_⟩
  rw [← loc_resc]
  exact hd' _ (Ctx.toLoc_mem_K.2
    ⟨by simpa using (hx.mono (Ctx.pow_pi_le_one v d')).add (Ctx.at_one v), hx⟩)

/-- Deep elements of `G(k)` are deep in `X.G`. -/
theorem exists_inK_at (hn : 0 < n) (v : Place Z.k) {t : ℝ} (ht : 0 < t) :
    ∃ d, ∀ x : X.G, Z.InK v d (Z.toLoc v (rescG _ ha hb x)) → At v t (x.val - 1) := by
  obtain ⟨C, hC, h⟩ := ((QuaternionKernel.Algebra.isOrder_iff.1 Z.isOrder).toIsLat.isLat_comp v).bdd
  have hc : 0 < ‖(n : Kv v)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hn.ne')
  have hc1 := nv_nat_le v n
  have hc2 : ‖(n : Kv v)‖ ^ 2 ≤ ‖(n : Kv v)‖ := by
    rw [pow_two]; exact mul_le_of_le_one_left hc.le hc1
  obtain ⟨d, hd⟩ := QuaternionKernel.Algebra.exists_pi_pow_le (v := v)
    (show 0 < ‖(n : Kv v)‖ ^ 2 * t / C by positivity)
  refine ⟨d, fun x hx => ?_⟩
  rw [← loc_resc] at hx
  obtain ⟨y, hy, e⟩ := (inK_iff_deep Z).1 hx
  have hb' : Bd (‖(n : Kv v)‖ ^ 2 * t) ((Z.toLoc v (rescG _ ha hb x)).val - 1) := by
    rw [← loc_resc, ← e]
    exact ((h y hy).smul (pi v ^ d)).mono ((le_div_iff₀ hC).1 hd)
  obtain ⟨h0, h1, h2, h3⟩ := bd_iff.1 hb'
  have key : ∀ {u w : ℝ}, ‖(n : Kv v)‖ ^ 2 ≤ u → 0 ≤ w → u * w ≤ ‖(n : Kv v)‖ ^ 2 * t →
      w ≤ t := fun hu hw h => le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hu hw).trans h) (by positivity)
  change ‖emb v ((n : Z.k) * x.val.imI) - 0‖ ≤ _ at h1
  change ‖emb v ((n : Z.k) * x.val.imJ) - 0‖ ≤ _ at h2
  change ‖emb v ((n : Z.k) ^ 2 * x.val.imK) - 0‖ ≤ _ at h3
  simp only [sub_zero, map_mul, map_pow, map_natCast, norm_mul, norm_pow] at h1 h2 h3
  unfold At
  rw [map_sub, map_one]
  refine bd_iff.2 ⟨key (hc2.trans hc1) (norm_nonneg _) ((one_mul _).trans_le h0), ?_, ?_, ?_⟩
  · change ‖emb v x.val.imI - 0‖ ≤ _
    rw [sub_zero]; exact key hc2 (norm_nonneg _) h1
  · change ‖emb v x.val.imJ - 0‖ ≤ _
    rw [sub_zero]; exact key hc2 (norm_nonneg _) h2
  · change ‖emb v x.val.imK - 0‖ ≤ _
    rw [sub_zero]; exact key le_rfl (norm_nonneg _) h3

/-- The link through a rescaling with integral structure constants. -/
def mkLink (hR : FiniteRam Z.toAlg) (hn : 0 < n) : Link Z :=
  have hc : (n : Z.k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let V := (Set.Finite.toFinset hR)
  have hV : ∀ v, v ∈ V ↔ Z.Ram v := fun v => Set.Finite.mem_toFinset hR
  let E : Env Z.k := ⟨X, V, fun v hv => by
    obtain ⟨ha0, hb0⟩ : Z.a ≠ 0 ∧ Z.b ≠ 0 :=
      ⟨fun h => X.a_ne (by rw [ha, h, mul_zero]), fun h => X.b_ne (by rw [hb, h, mul_zero])⟩
    exact splits_scale (map_scale _ ha) (map_scale _ hb)
      (splits_of_aniso ((map_ne_zero _).2 ha0) ((map_ne_zero _).2 hb0) (mt (hV v).2 hv))⟩
  let ψ : Z.G →* X.G := rescG _ (inv_scale hc ha) (inv_scale hc hb)
  have hψ : ∀ g, rescG _ ha hb (ψ g) = g := fun g => SL1.ext (resc_resc hc ha hb g.val)
  { E := E
    mem_V := hV
    aniso := fun v hv => aniso_scale (Nat.cast_ne_zero.2 hn.ne') (map_scale _ ha)
      (map_scale _ hb) ((hV v).1 hv)
    f := (toUnit X).comp ψ
    inj := fun g h e => by
      rw [← hψ g, ← hψ h, SL1.ext (x := ψ g) (y := ψ h) (congrArg Units.val e)]
    mem := fun g => toUnit_mem_S (E := E) (ψ g)
    surj := fun u hu => by
      obtain ⟨x, rfl⟩ := exists_toUnit (E := E) hu
      refine ⟨rescG _ ha hb x, congrArg (toUnit X) (SL1.ext ?_)⟩
      change resc _ _ _ (resc _ ha hb x.val) = x.val
      ext <;> simp [resc] <;> field_simp
    deep := fun d => by
      choose t ht htx using fun v => exists_at_inK Z ha hb v d
      obtain ⟨r, hr⟩ := E.exists_rad_le t fun v _ => ht v
      exact ⟨r, fun g hg v hv => hψ g ▸ htx v (ψ g) ((hg.1 v hv).mono (hr v hv))⟩
    shallow := fun r => by
      choose d hd using fun v => exists_inK_at Z ha hb hn v (E.rad_pos r v)
      refine ⟨V.sup d, fun g hg => ⟨fun v hv => hd v (ψ g) ?_, (ψ g).norm_eq⟩⟩
      rw [hψ]
      exact QuaternionKernel.Group.inK_mono (Finset.le_sup hv) (hg v hv) }

end Cmp

theorem mem_gammaW_ram {Z : Setup} (hO : OrderApi Z) (g : Z.G) : g ∈ Z.GammaW {v | ¬ Z.Ram v} :=
  QuaternionKernel.Group.mem_gammaW_iff.2 fun v hv => QuaternionKernel.Group.inK_zero.2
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
theorem Link.full {Z : Setup} (L : Link Z) (hcore : SemiCore) (hB : Bg Z)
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
  obtain ⟨r, hr⟩ := exists_dense hnorm hidx
  have hF := hcore Z.k L.E L.aniso (N.map f) r hle hnorm hidx hr (L.no_char hA hr)
  obtain ⟨d, hd⟩ := L.shallow r
  have hI := QuaternionKernel.Group.prod_pow_ne_bot L.E.V fun _ => d
  refine ⟨QuaternionKernel.Group.levOut _ hI, fun g hg => ?_⟩
  refine (Subgroup.mem_map_iff_mem hinj).1 (hF (hd g fun v hv => ?_))
  have hvW : v ∉ (Z.S : Set (Place Z.k)) ∪ {v | ¬ Z.Ram v} := fun h => h.elim
    (fun h => hB.red.1 v h ((L.mem_V v).1 hv)) fun h => h ((L.mem_V v).1 hv)
  have := (QuaternionKernel.Group.mem_congW_iff (QuaternionKernel.Group.levOut _ hI).2.1).1 hg v hvW
  rwa [← QuaternionKernel.Group.ordI_eq v (QuaternionKernel.Group.levOut _ hI).2.1, QuaternionKernel.Group.ordI_levOut hI hvW,
    QuaternionKernel.Group.ordI_prod, ite_eq_left hv] at this

end Sem

/-- **The semilocal congruence subgroup property**, assuming `SemiCore`. -/
theorem full : SemiCore → ∀ Z : Setup, Bg Z → SemiAb Z → SemiFull Z := by
  intro hcore Z hB hA
  obtain ⟨n, X, hn, ha, hb⟩ := QuaternionKernel.Approx.exists_ctx Z.toAlg
  exact (Sem.mkLink Z ha hb hB.ord.finite_ram hn).full hcore hB hA

end

end Metaplectic
