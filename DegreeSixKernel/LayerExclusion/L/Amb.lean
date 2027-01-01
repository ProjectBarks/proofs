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
public import DegreeSixKernel.LayerExclusion.L.Site
import all DegreeSixKernel.Imports

@[expose] public section

attribute [-ext] TauCeti.AlgebraicGeometry.WeilDivisor.ext
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

section
/-! # The `c`-stable compact open subgroup and shared lemmas at a site. -/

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

variable {Z : Setup} {v : Place}

/-! ## The pro-`p` property -/

theorem pow_sub_one_aux {k : ℕ} (hk : 1 ≤ k) {A : M6 (Kv v)} (hA : MDp k A) (m : ℕ) :
    MDp (k + 1) ((1 + A) ^ m - 1 - m • A) := by
  induction m with
  | zero => intro i j; simpa using Dp.zero (v := v) (k + 1)
  | succ m ih =>
    have hB : MDp k ((1 + A) ^ m - 1) := by
      simpa using (ih.mono (Nat.le_succ k)).add (hA.nsmul m)
    have : (1 + A) ^ (m + 1) - 1 - (m + 1) • A =
        ((1 + A) ^ m - 1 - m • A) + ((1 + A) ^ m - 1) * A := by
      rw [pow_succ, succ_nsmul]; noncomm_ring
    rw [this]; exact ih.add ((hB.mul hA).mono (by omega))

theorem pow_prime_mem_Cg {k : ℕ} (hk : 1 ≤ k) {g : G6 v} (hg : g ∈ Cg v k) :
    g ^ v.prime ∈ Cg v (k + 1) := by
  have h := pow_sub_one_aux hk hg v.prime
  rw [add_sub_cancel] at h
  have h2 : MDp (k + 1) (v.prime • (mat g - 1)) := fun i j => by
    rw [Matrix.smul_apply, nsmul_eq_mul, add_comm]
    exact (show Dp v 1 (v.prime : Kv v) by simpa using Dp.self (v := v) 1).mul (hg i j)
  rw [mem_Cg, mat_pow]; simpa using h.add h2

theorem pow_pow_mem_Cg {k : ℕ} (hk : 1 ≤ k) {g : G6 v} (hg : g ∈ Cg v k) (j : ℕ) :
    g ^ v.prime ^ j ∈ Cg v (k + j) := by
  induction j with
  | zero => simpa using hg
  | succ j ih => rw [pow_succ, pow_mul]; exact pow_prime_mem_Cg (k := k + j) (by omega) ih

/-! ## Covers -/

/-- Move the representatives of a cover into the covered subgroup. -/
theorem exists_cover_sub {G : Type} [Group G] (D U : Subgroup G) (T : Finset G)
    (h : ∀ x ∈ D, ∃ t ∈ T, t⁻¹ * x ∈ U) :
    ∃ T' : Finset D, T'.card ≤ T.card ∧ ∀ x : D, ∃ t ∈ T', ((t⁻¹ * x : D) : G) ∈ U := by
  classical
  let r : G → D := fun t => if h : ∃ x : D, t⁻¹ * x ∈ U then h.choose else 1
  refine ⟨T.image r, Finset.card_image_le, fun x => ?_⟩
  obtain ⟨t, ht, hx⟩ := h x x.2
  have hex : ∃ x : D, t⁻¹ * x ∈ U := ⟨x, hx⟩
  refine ⟨r t, Finset.mem_image_of_mem _ ht, ?_⟩
  have : r t = hex.choose := dite_eq_left hex
  rw [this]
  have := mul_mem (inv_mem hex.choose_spec) hx
  rwa [show (t⁻¹ * (hex.choose : G))⁻¹ * (t⁻¹ * x) = ((hex.choose⁻¹ * x : D) : G) by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]; group] at this

/-! ## The `c`-stable groups -/

namespace Ctx
variable (W : Ctx Z)

/-- `S ∩ c(S)`. -/
def sym (S : Subgroup W.X.A) : Subgroup W.X.A := S ⊓ S.comap W.cA

theorem cA_mem_sym {S : Subgroup W.X.A} {x : W.X.A} (hx : x ∈ W.sym S) : W.cA x ∈ W.sym S :=
  ⟨hx.2, show W.cA (W.cA x) ∈ S by rw [cA_cA]; exact hx.1⟩

/-- `K ∩ c(K)`. -/
abbrev Kc : Subgroup W.X.A := W.sym W.K1

/-- `θ⁻¹(K ∩ c(K))`. -/
abbrev Δc : Subgroup W.X.E := W.Kc.comap W.X.θ

/-- The preimage of `K ∩ c(K)` in `Ec`. -/
abbrev Bc : Subgroup W.Ec := W.Kc.comap W.π

theorem cE_mem_Δc {e : W.X.E} (he : e ∈ W.Δc) : W.cE e ∈ W.Δc := by
  rw [Subgroup.mem_comap, θ_cE']; exact W.cA_mem_sym he

theorem cEc_mem_Bc {b : W.Ec} (hb : b ∈ W.Bc) : W.cEc b ∈ W.Bc := by
  rw [Subgroup.mem_comap, π_cEc]; exact W.cA_mem_sym hb

theorem isOpen_Δc : IsOpen (W.Δc : Set W.X.E) := by
  have : (W.Δc : Set W.X.E) = (W.Δ : Set W.X.E) ∩ W.cE ⁻¹' W.Δ := Set.ext fun e =>
    and_congr_right fun _ => by
      change W.cA (W.X.θ e) ∈ W.K1 ↔ W.X.θ (W.cE e) ∈ W.K1
      rw [θ_cE']
  rw [this]; exact W.isOpen_Δ.inter (W.isOpen_Δ.preimage W.continuous_cE)

theorem isCompact_Δc : IsCompact (W.Δc : Set W.X.E) :=
  W.isCompact_Δ.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ W.isOpen_Δc) fun _ h => h.1

theorem isOpen_sym {S : Subgroup W.X.A} (hS : IsOpen (S : Set W.X.A)) :
    IsOpen (W.sym S : Set W.X.A) := by
  have h1 : IsOpen (S.comap W.X.θ : Set W.X.E) := hS.preimage W.X.continuous_θ
  have h2 := W.isOpen_map (U := S.comap W.X.θ ⊓ (S.comap W.X.θ).comap W.cE)
    (h1.inter (h1.preimage W.continuous_cE))
  convert h2 using 1
  ext x
  constructor
  · intro hx
    refine ⟨W.lft x, ⟨?_, ?_⟩, W.θ_lft x⟩
    · change W.X.θ _ ∈ S; rw [θ_lft]; exact hx.1
    · change W.X.θ (W.cE _) ∈ S; rw [θ_cE', θ_lft]; exact hx.2
  · rintro ⟨e, ⟨h3, h4⟩, rfl⟩
    refine ⟨h3, ?_⟩
    change W.X.θ (W.cE e) ∈ S at h4
    rwa [θ_cE'] at h4

/-- `Γ ∩ c(Γ)`. -/
def Γc : Subgroup Z.Gamma := W.Δc.comap (W.X.ι.comp (Subgroup.subtype _))

instance : W.Γc.FiniteIndex := finiteIndex_comap _ W.isCompact_Δ (fun g => (W.gam g).2) W.isOpen_Δc

theorem mem_Γc {g : Z.Gamma} (h : Inv.cG W.I g ∈ arith Z.φ Z.maxO.1 ∅) : g ∈ W.Γc :=
  ⟨(W.gam g).2, show W.cA (W.X.θ (W.X.ι g)) ∈ W.K1 by rw [cA_ι]; exact (W.gam ⟨_, h⟩).2⟩

/-- `θ⁻¹(K ∩ c(K)) ⋊ ⟨c⟩`. -/
def Amb : Subgroup W.TE := Tw.sub W.Δc fun _ => W.cE_mem_Δc

/-- The same over `Ec`. -/
def AmbB : Subgroup W.TB := Tw.sub W.Bc fun _ => W.cEc_mem_Bc

theorem mem_Amb {x : W.TE} : x ∈ W.Amb ↔ x.g ∈ W.Δc := Iff.rfl
theorem mem_AmbB {x : W.TB} : x ∈ W.AmbB ↔ x.g ∈ W.Bc := Iff.rfl

/-- `Amb → AmbB`. -/
def amb : W.Amb →* W.AmbB := W.θT.subgroupComap W.AmbB

theorem coe_amb (x : W.Amb) : (W.amb x : W.TB) = W.θT x := rfl

/-- `Δc → Amb`. -/
def inlA : W.Δc →* W.Amb := (Tw.inl.comp W.Δc.subtype).codRestrict W.Amb fun e => e.2

/-- `Bc → AmbB`. -/
def inlB : W.Bc →* W.AmbB := (Tw.inl.comp W.Bc.subtype).codRestrict W.AmbB fun e => e.2

/-- `Γ ∩ c(Γ) → Δc`. -/
def gΔ : W.Γc →* W.Δc := (W.X.ι.comp (Subgroup.subtype _)).subgroupComap W.Δc

/-- `Γ ∩ c(Γ) → Amb`. -/
def gA : W.Γc →* W.Amb := W.inlA.comp W.gΔ

theorem coe_gA (g : W.Γc) : (W.gA g : W.TE) = W.gE g := rfl

/-- The involution in `Amb`. -/
def cAmb : W.Amb := ⟨Tw.cc, one_mem W.Δc⟩

theorem coe_cAmb : (W.cAmb : W.TE) = Tw.cc := rfl

theorem ker_le_Amb : W.θT.ker ≤ W.Amb := fun x hx => show W.X.θ x.g ∈ W.Kc by
    rw [show W.X.θ x.g = 1 from W.C0_le (W.mem_ker_θT.1 hx).1]; exact one_mem _

/-- `θT` is surjective. -/
theorem θT_surj : Function.Surjective W.θT := Tw.map_surj W.qc_surj

/-- The kernel of `θT`. -/
def kT : W.X.C0 ≃* W.θT.ker where
  toFun c := ⟨Tw.inl c, W.mem_ker_θT.2 ⟨c.2, rfl⟩⟩
  invFun x := ⟨x.1.g, (W.mem_ker_θT.1 x.2).1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Tw.ext rfl (W.mem_ker_θT.1 x.2).2.symm)
  map_mul' _ _ := rfl

theorem coe_kT (c : W.X.C0) : (W.kT c : W.TE) = Tw.inl (c : W.X.E) := rfl

theorem continuous_kT : Continuous W.kT :=
  (Tw.continuous_inl.comp continuous_subtype_val).subtype_mk _

theorem continuous_kT_symm : Continuous W.kT.symm :=
  (Tw.continuous_g.comp continuous_subtype_val).subtype_mk _

theorem ker_θT_eq : (W.θT.ker : Set W.TE) = Tw.inl '' W.X.C0 := by
  ext x
  exact ⟨fun h => ⟨x.g, (W.mem_ker_θT.1 h).1, Tw.ext rfl (W.mem_ker_θT.1 h).2.symm⟩,
    fun ⟨c, hc, e⟩ => e ▸ W.mem_ker_θT.2 ⟨hc, rfl⟩⟩

theorem isCompact_ker_θT : IsCompact (W.θT.ker : Set W.TE) := by
  rw [ker_θT_eq]; exact Tw.isCompact_inl W.isCompact_C0

instance : CompactSpace W.θT.ker := isCompact_iff_compactSpace.1 W.isCompact_ker_θT

theorem isOpenMap_θT : IsOpenMap W.θT := Tw.isOpenMap_map W.isOpenMap_qc
theorem continuous_θT : Continuous W.θT := Tw.continuous_map W.continuous_qc

end Ctx

theorem cm_inl {G : Type} [Group G] [Inv2 G] (a b : G) : cm (Tw.inl a) (Tw.inl b) = Tw.inl (cm a b) :=
  (map_cm _ _ _).symm

namespace Ctx
variable (W : Ctx Z)

/-- A subgroup of the kernel of `θT`, seen in `Ghat`. -/
def ofT (N : Subgroup W.TE) : Subgroup W.X.E := N.comap Tw.inl

instance (N : Subgroup W.TE) [N.Normal] : (W.ofT N).Normal := Subgroup.Normal.comap ‹_› _

theorem isLayer_ofT {N : Subgroup W.TE} [N.Normal] (hle : N ≤ W.θT.ker)
    (hcl : IsClosed (N : Set W.TE)) : W.X.IsLayer (W.ofT N) :=
  ⟨fun _ h => W.C0_le (W.mem_ker_θT.1 (hle h)).1, inferInstance, hcl.preimage Tw.continuous_inl⟩

theorem mem_ofT_iff {N : Subgroup W.TE} (hle : N ≤ W.θT.ker) {x : W.TE} (hx : x ∈ W.θT.ker) :
    x ∈ N ↔ x.g ∈ W.ofT N := by
  obtain ⟨g, b⟩ := x
  obtain ⟨-, rfl⟩ := W.mem_ker_θT.1 hx
  rfl

/-- Lemma 4(b) over `Ghat ⋊ ⟨c⟩`. -/
theorem fixes_ofT {N : Subgroup W.TE} [N.Normal] {v : Place} (hv : ¬ Z.An v)
    (h : ∀ b ∈ W.Dv' v, ∃ x : W.TE, W.θT x = Tw.inl b ∧ ∀ c ∈ W.θT.ker, cm x c ∈ N) :
    W.X.Fixes (W.ofT N) v := by
  refine W.fixes_of_centralizes hv _ (cenMod (W.ofT N) W.X.C0) (fun g => ?_)
    fun e he => mem_cenMod.1 he
  obtain ⟨b, hb, hbg⟩ := W.exists_mem_Dv' hv g
  obtain ⟨⟨e, _ | _⟩, hx, hc⟩ := h b hb
  · have hx' : W.qc e = b := congrArg Tw.g hx
    refine ⟨e, mem_cenMod.2 fun c hc0 => ?_, by rw [← hbg, ← hx']; rfl⟩
    have : cm (Tw.inl e) (Tw.inl c) ∈ N := hc (Tw.inl c) (W.mem_ker_θT.2 ⟨hc0, rfl⟩)
    rwa [cm_inl] at this
  · exact Bool.noConfusion (congrArg Tw.b hx)

/-- A level over which the splitting and its `c`-image land in a given neighbourhood of `1`. -/
theorem exists_lev_sg {U : Set W.Ec} (hU : U ∈ 𝓝 (1 : W.Ec)) :
    ∃ m : Lev, ∀ x ∈ W.K (W.spl.n.mul m), W.spl.sg x ∈ U ∧ W.cEc (W.spl.sg x) ∈ U := by
  have hV : W.π '' ((W.spl.O : Set W.Ec) ∩ U) ∈ 𝓝 (1 : W.X.A) := by
    have := W.isOpenMap_π.image_mem_nhds (inter_mem (W.spl.isOpen.mem_nhds (one_mem _)) hU)
    rwa [map_one] at this
  obtain ⟨m, hm⟩ := W.exists_K_sub hV
  have key : ∀ x ∈ W.K m, W.spl.sg x ∈ U := fun x hx => by
    obtain ⟨o, ⟨ho, hoU⟩, rfl⟩ := hm hx
    rwa [W.spl.sg_eq ho]
  refine ⟨(Inv.lev W.I).mul m, fun x hx => ⟨key x (W.K_anti (dvd_mul_left _ _) (W.spl.le_m _ hx)), ?_⟩⟩
  rw [W.spl.cEc_sg (W.spl.le_n _ hx)]
  exact key _ (W.cA_mem_K (W.spl.le_m _ hx))

/-- `sg(S)` inside `Ec`. -/
def sgS (S : Subgroup W.X.A) : Subgroup W.Ec := W.spl.O ⊓ S.comap W.π

theorem mem_sgS {S : Subgroup W.X.A} {b : W.Ec} : b ∈ W.sgS S ↔ b ∈ W.spl.O ∧ W.π b ∈ S := Iff.rfl

theorem eq_sg_of_mem {S : Subgroup W.X.A} {b : W.Ec} (hb : b ∈ W.sgS S) : b = W.spl.sg (W.π b) :=
  (W.spl.sg_eq hb.1).symm

theorem sg_mem_sgS {S : Subgroup W.X.A} (hS : S ≤ W.K W.spl.n) {x : W.X.A} (hx : x ∈ S) :
    W.spl.sg x ∈ W.sgS S := ⟨W.spl.sg_mem (hS hx), show W.π _ ∈ S by rwa [W.spl.π_sg]⟩

/-- A cover of `K` by cosets of `K(n) ∩ c(K(n))`. -/
theorem exists_cover_K (n : Lev) : ∃ T : Finset W.X.A,
    ∀ x ∈ W.K1, ∃ t ∈ T, t⁻¹ * x ∈ W.sym (W.K n) := by
  classical
  obtain ⟨T, hT⟩ := exists_finite_cover (U := (W.sym (W.K n)).comap W.X.θ) W.isCompact_Δ
    ((W.isOpen_sym (W.isOpen_K n)).preimage W.X.continuous_θ)
  refine ⟨T.image W.X.θ, fun x hx => ?_⟩
  obtain ⟨e, he, hc⟩ := hT _ (W.lift ⟨x, hx⟩).2
  refine ⟨_, Finset.mem_image_of_mem _ he, ?_⟩
  have : W.X.θ (e⁻¹ * W.lift ⟨x, hx⟩) ∈ W.sym (W.K n) := hc
  rwa [map_mul, map_inv, θ_lift] at this

end Ctx

/-! ## At a site -/

namespace Site
variable {W : Ctx Z} {m : Lev} (S : Site W m)

/-- The level outside `v`. -/
abbrev lv (_S : Site W m) : Lev := W.spl.n.mul m

theorem inK_cV {k : ℕ} {g : Z.Gv S.v} (h : Z.InK S.v k g) : Z.InK S.v k (Inv.cV W.I S.v g) :=
  Inv.inK_cV W.I (by rwa [Inv.loss_eq_zero W.I S.hr, zero_add])

theorem cmp_cA_mem (F : Frame S.M) {k : ℕ} {x : W.X.A} (h : F.cmp W x ∈ Cg S.v k) :
    F.cmp W (W.cA x) ∈ Cg S.v k := by
  change F.e (W.X.comp S.v (W.cA x)) ∈ _
  rw [W.comp_cA]; exact F.mem_Cg.2 (S.inK_cV (F.mem_Cg.1 h))

theorem cA_inc_mem (F : Frame S.M) {k : ℕ} {g : G6 S.v} (h : g ∈ Cg S.v k) :
    F.e (Inv.cV W.I S.v (F.e.symm g)) ∈ Cg S.v k := F.mem_Cg.2 (S.inK_cV (F.symm_mem.2 h))

theorem inc_mem_Kc (F : Frame S.M) {g : G6 S.v} (h : g ∈ Cg S.v 0) : F.inc W g ∈ W.Kc :=
  ⟨F.inc_mem.2 h, show W.cA _ ∈ W.K1 by rw [F.cA_inc]; exact F.inc_mem.2 (S.cA_inc_mem F h)⟩

theorem out_mem_Kc {x : W.X.A} (h : x ∈ W.Kc) : W.out S.v x ∈ W.Kc :=
  ⟨W.out_mem_K h.1 _, show W.cA _ ∈ W.K1 by rw [W.cA_out]; exact W.out_mem_K h.2 _⟩

theorem comp_cA_eq_one {x : W.X.A} (h : W.X.comp S.v x = 1) : W.X.comp S.v (W.cA x) = 1 := by
  rw [W.comp_cA, h, map_one]

/-- The `c`-stable part of `Vk k`. -/
def Vs (k : ℕ) : Subgroup W.X.A := W.sym (S.Vk k)

theorem Vs_le (k : ℕ) : S.Vs k ≤ W.K W.spl.n := fun _ h => W.spl.le_n m (S.Vk_le (k := k) h.1)

theorem Vs_le_Kc (k : ℕ) : S.Vs k ≤ W.Kc := fun x h =>
  ⟨W.K_le _ (S.Vk_le (k := k) h.1), W.K_le _ (S.Vk_le (k := k) (x := W.cA x) h.2)⟩

theorem conj_mem_Vs {k : ℕ} {a h : W.X.A} (ha : a ∈ W.Kc) (hh : h ∈ S.Vs k) :
    a * h * a⁻¹ ∈ S.Vs k := ⟨S.conj_mem_Vk ha.1 hh.1, show W.cA _ ∈ S.Vk k by
      rw [map_mul, map_mul, map_inv]; exact S.conj_mem_Vk ha.2 hh.2⟩

theorem isOpen_Vk (k : ℕ) : IsOpen (S.Vk k : Set W.X.A) := by
  let l : Lev := S.lv.mul ⟨S.v.prime ^ k, pow_ne_zero _ (prime_prime _).ne_zero⟩
  refine Subgroup.isOpen_mono (H₁ := W.K l) (fun x hx => ⟨?_, W.K_anti (dvd_mul_right _ _)
    (W.out_mem_K hx _)⟩) (W.isOpen_K l)
  exact S.F.mem_Cg.2 ((inKn_pow k).1 (inKn_mono W.hO l.2 (dvd_mul_left _ _) (W.mem_K.1 hx _)))

theorem isOpen_Vs (k : ℕ) : IsOpen (S.Vs k : Set W.X.A) := W.isOpen_sym (S.isOpen_Vk k)

/-- `sg(Vs k)`. -/
abbrev VL (k : ℕ) : Subgroup W.Ec := W.sgS (S.Vs k)

theorem VL_le (k : ℕ) : S.VL k ≤ W.Bc := fun _ h => S.Vs_le_Kc k h.2

theorem cEc_mem_VL {k : ℕ} {b : W.Ec} (hb : b ∈ S.VL k) : W.cEc b ∈ S.VL k := by
  rw [W.eq_sg_of_mem hb, W.spl.cEc_sg (S.Vs_le k hb.2)]
  exact W.sg_mem_sgS (S.Vs_le k) (W.cA_mem_sym hb.2)

theorem conj_mem_VL {k : ℕ} {a b : W.Ec} (ha : a ∈ W.Bc) (hb : b ∈ S.VL k) :
    a * b * a⁻¹ ∈ S.VL k := by
  rw [W.eq_sg_of_mem hb, W.spl.conj_sg ha.1 (S.Vs_le k hb.2)]
  exact W.sg_mem_sgS (S.Vs_le k) (S.conj_mem_Vs ha hb.2)

theorem inc_le (F : Frame S.M) {g : G6 S.v} (h : g ∈ Cg S.v 0) : F.inc W g ∈ W.K S.lv :=
  (F.inc_mem_K S.nd').2 h

theorem inc_le' (F : Frame S.M) {g : G6 S.v} (h : g ∈ Cg S.v 0) : F.inc W g ∈ W.K W.spl.n :=
  (F.inc_mem_K S.ndn).2 h

/-- The splitting over `K_v`. -/
abbrev sL (F : Frame S.M) (g : G6 S.v) : W.Ec := W.spl.sg (F.inc W g)

theorem uL_eq (F : Frame S.M) {x : Vc S.v} (hx : Dp2 0 x) : F.uL W x = S.sL F (un x) :=
  F.uL_eq_sg S.two S.ndn hx

/-- Splitting `sg x` into its parts at and outside `v`. -/
theorem sg_split (F : Frame S.M) {x : W.X.A} (hx : x ∈ W.K S.lv) :
    W.spl.sg x = S.sL F (F.cmp W x) * W.spl.sg (W.out S.v x) := by
  rw [sL, ← W.spl.sg_mul (S.inc_le' F (F.cmp_mem (W.K_le _ hx)))
    (W.spl.le_n m (W.out_mem_K hx _)), F.inc_cmp_mul_out]

theorem odd_pow (j : ℕ) : Odd (S.v.prime ^ j) :=
  ((prime_prime _).odd_of_ne_two fun h => S.two (h ▸ dvd_rfl)).pow

/-- Some `K_v(j)` has its splitting inside a given open subgroup. -/
theorem exists_Cg_sg (F : Frame S.M) {U : Subgroup W.Ec} (hU : IsOpen (U : Set W.Ec)) :
    ∃ j : ℕ, ∀ g ∈ Cg S.v j, S.sL F g ∈ U := by
  obtain ⟨N, hN⟩ := W.exists_K_le (U := (W.spl.O ⊓ U).map W.π) (W.isOpenMap_π _ (W.spl.isOpen.inter hU))
  refine ⟨N.1.factorization S.v.prime, fun g hg => ?_⟩
  have hmem : F.inc W g ∈ W.K N := W.incl_mem_K.2 (F.symm_mem.2 hg)
  obtain ⟨o, ⟨ho, hoU⟩, e⟩ := hN hmem
  rwa [sL, ← e, W.spl.sg_eq ho]

/-- Conjugation of the splitting over `K_v(a)`, `a ≥ 1`, by any element. -/
theorem conj_sL (F : Frame S.M) {a : ℕ} (ha : 1 ≤ a) (b : W.Ec)
    (hb : ∀ g ∈ Cg S.v a, (F.cmp W (W.π b))⁻¹ * g * F.cmp W (W.π b) ∈ Cg S.v 0)
    {g : G6 S.v} (hg : g ∈ Cg S.v a) :
    b⁻¹ * S.sL F g * b = S.sL F ((F.cmp W (W.π b))⁻¹ * g * F.cmp W (W.π b)) := by
  have e : ∀ g, F.inc W ((F.cmp W (W.π b))⁻¹ * g * F.cmp W (W.π b)) =
      (W.π b)⁻¹ * F.inc W g * W.π b := fun g => by
    have := F.conj_inc (W.π b)⁻¹ g
    rw [inv_inv, map_inv, inv_inv] at this; exact this.symm
  have h0 : g ∈ Cg S.v 0 := Cg_anti (Nat.zero_le _) hg
  obtain ⟨j, hj⟩ := S.exists_Cg_sg F (U := W.spl.O.comap (MulAut.conj b⁻¹).toMonoidHom)
    (W.spl.isOpen.preimage (show Continuous fun o : W.Ec => b⁻¹ * o * b⁻¹⁻¹ by fun_prop))
  refine W.spl.eq_of_odd' (by rw [sL, W.spl.π_sg, e]; simp) ⟨_, S.odd_pow j, ?_⟩
    (W.spl.odd'_of_mem (W.spl.sg_mem (S.inc_le' F (hb g hg))))
  have h2 := hj _ (Cg_anti (Nat.le_add_left _ _) (pow_pow_mem_Cg ha hg j))
  change b⁻¹ * W.spl.sg (F.inc W _) * b⁻¹⁻¹ ∈ W.spl.O at h2
  rw [inv_inv, map_pow, W.spl.sg_pow (S.inc_le' F h0)] at h2
  have h3 := conj_pow (a := b⁻¹) (b := S.sL F g) (i := S.v.prime ^ j)
  rw [inv_inv] at h3
  rwa [h3]

/-- Conjugating the splitting by `bL`. -/
theorem conj_bL_sL (F : Frame S.M) (n : ℕ) {g : G6 S.v} (hg : g ∈ Cg S.v (1 + 3 * (2 * n))) :
    (F.bL W n)⁻¹ * S.sL F g * F.bL W n = S.sL F ((bb S.v (2 * n))⁻¹ * g * bb S.v (2 * n)) := by
  have := S.conj_sL F (a := 1 + 3 * (2 * n)) (Nat.le_add_right _ _) (F.bL W n)
    (fun g hg => by
      rw [Frame.π_bL, Frame.cmp_inc]
      exact Cg_anti (Nat.zero_le _) (conj_bb_inv_mem_Cg hg)) hg
  rwa [Frame.π_bL, Frame.cmp_inc] at this

theorem sL_mul (F : Frame S.M) {g h : G6 S.v} (hg : g ∈ Cg S.v 0) (hh : h ∈ Cg S.v 0) :
    S.sL F (g * h) = S.sL F g * S.sL F h := by
  rw [sL, map_mul, W.spl.sg_mul (S.inc_le' F hg) (S.inc_le' F hh)]

theorem sL_pow (F : Frame S.M) {g : G6 S.v} (hg : g ∈ Cg S.v 0) (k : ℕ) :
    S.sL F (g ^ k) = S.sL F g ^ k := by
  rw [sL, map_pow, W.spl.sg_pow (S.inc_le' F hg)]

theorem sL_mem_Bc (F : Frame S.M) {g : G6 S.v} (hg : g ∈ Cg S.v 0) : S.sL F g ∈ W.Bc := by
  rw [Subgroup.mem_comap, sL, W.spl.π_sg]; exact S.inc_mem_Kc F hg

theorem sg_mem_Bc {x : W.X.A} (hx : x ∈ W.K S.lv) (hx' : W.cA x ∈ W.K S.lv) :
    W.spl.sg x ∈ W.Bc := by
  rw [Subgroup.mem_comap, W.spl.π_sg]; exact ⟨W.K_le _ hx, W.K_le _ hx'⟩

/-- The cocharacters of two frames have conjugate canonical lifts. -/
theorem exists_conj_bL (F F' : Frame S.M) : ∃ w ∈ Cg S.v 0, ∀ n,
    S.sL F' w * F.bL W n * (S.sL F' w)⁻¹ = F'.bL W n := by
  obtain ⟨w, hw, h⟩ := F.exists_conj_bb F'
  refine ⟨w, hw, fun n => ?_⟩
  rw [Frame.bL, Frame.bL, W.cen2.conj_sqL, sL, W.spl.π_sg]
  congr 1
  have : F.inc W (bb S.v n) = F'.inc W (F.chg F' (bb S.v n)) := (F'.inc_e _).symm
  rw [this, ← map_inv, ← map_mul, ← map_mul, h, mul_inv_cancel_right]

/-! ### Covers -/

theorem mem_Vs_of {k : ℕ} {x : W.X.A} (h1 : S.F.cmp W x ∈ Cg S.v k)
    (h2 : W.out S.v x ∈ W.sym (W.K S.lv)) : x ∈ S.Vs k :=
  ⟨⟨h1, h2.1⟩, S.cmp_cA_mem S.F h1, show W.out S.v (W.cA x) ∈ W.K S.lv by
    rw [← W.cA_out]; exact h2.2⟩

theorem out_mem_of_Vs {k : ℕ} {x : W.X.A} (h : x ∈ S.Vs k) : W.out S.v x ∈ W.sym (W.K S.lv) :=
  ⟨h.1.2, show W.cA _ ∈ W.K S.lv by rw [W.cA_out]; exact h.2.2⟩

/-- A cover of `Bc` by cosets of `VL k`. -/
theorem exists_cover : ∃ c₀ : ℕ, ∀ k, ∃ T : Finset W.Bc,
    T.card ≤ c₀ * (S.v.prime ^ k) ^ 36 ∧ ∀ x : W.Bc, ∃ t ∈ T, ((t⁻¹ * x : W.Bc) : W.Ec) ∈ S.VL k := by
  classical
  obtain ⟨T₀, hT₀⟩ := W.exists_cover_K S.lv
  obtain ⟨z, -, hz⟩ := W.exists_zc
  refine ⟨2 * T₀.card, fun k => ?_⟩
  obtain ⟨T₁, hT₁, -, hcov⟩ := exists_cover_Cg (v := S.v) k
  let T : Finset W.Ec := (T₀ ×ˢ T₁ ×ˢ ({1, z} : Finset W.Ec)).image fun p =>
    W.cen2.lf (S.F.inc W p.2.1 * W.out S.v p.1) * p.2.2
  obtain ⟨T', hT', h⟩ := exists_cover_sub W.Bc (S.VL k) T fun x hx => by
    obtain ⟨t, ht, htx⟩ := hT₀ _ hx.1
    obtain ⟨g, hg, hgx⟩ := hcov _ (S.F.cmp_mem hx.1)
    set y := S.F.inc W g * W.out S.v t
    have hy : y⁻¹ * W.π x ∈ S.Vs k := S.mem_Vs_of (by simpa [y] using hgx) (by
      rw [map_mul, map_inv, map_mul, Frame.out_inc, one_mul, out_out, ← map_inv, ← map_mul]
      exact ⟨W.out_mem_K htx.1 _, show W.cA _ ∈ W.K S.lv by
        rw [W.cA_out]; exact W.out_mem_K htx.2 _⟩)
    obtain ⟨w, hw, e⟩ := Cen2.exists_of_eq (π := W.π) (b := W.cen2.lf y)
      (b' := x * (W.spl.sg (y⁻¹ * W.π x))⁻¹) (by simp)
    refine ⟨_, Finset.mem_image.2 ⟨(t, g, w), ?_, rfl⟩, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨ht, hg, hz w hw⟩
    · change (W.cen2.lf y * w)⁻¹ * x ∈ _
      rw [← e, mul_inv_rev, inv_inv, inv_mul_cancel_right]
      exact W.sg_mem_sgS (S.Vs_le k) hy
  refine ⟨T', hT'.trans (Finset.card_image_le.trans ?_), h⟩
  rw [Finset.card_product, Finset.card_product]
  calc _ ≤ T₀.card * ((S.v.prime ^ k) ^ 36 * 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hT₁ Finset.card_le_two)
    _ = _ := by ring

end Site

/-! ## Stabilizers -/

namespace Frame
variable {W : Ctx Z} {M : MatModel Z v} (F : Frame M)

/-- The projection to `G_v` of the image of a subgroup of `Ec`. -/
def proj (St : Subgroup W.Ec) : Subgroup (G6 v) := (St.map W.π).map (F.cmp W)

variable {F} {St : Subgroup W.Ec}

theorem mem_proj {b : W.Ec} (hb : b ∈ St) : F.cmp W (W.π b) ∈ F.proj St := ⟨_, ⟨b, hb, rfl⟩, rfl⟩

theorem cmp_eq_one {x : W.X.A} (h : W.X.comp v x = 1) : F.cmp W x = 1 := by
  change F.e _ = 1; rw [h, map_one]

theorem le_proj (hK : ∀ g ∈ Cg v 0, ∃ b ∈ St, W.π b = F.inc W g) : Cg v 0 ≤ F.proj St :=
  fun g hg => by
    obtain ⟨b, hb, e⟩ := hK g hg
    exact ⟨_, ⟨b, hb, rfl⟩, by rw [e, cmp_inc]⟩

/-- If `St` maps onto `K_v` but not onto `G_v`, its projection is not everything. -/
theorem proj_ne_top (hK : ∀ g ∈ Cg v 0, ∃ b ∈ St, W.π b = F.inc W g)
    (hmov : ∃ g, ∀ b ∈ St, W.π b ≠ F.inc W g) : F.proj St ≠ ⊤ := by
  intro h
  let H := (St.map W.π).comap (F.inc W)
  have hH : Cg v 0 ≤ H := fun g hg => hK g hg
  have htop : H = ⊤ := by
    by_contra hne
    obtain ⟨g, hg⟩ := hmov
    have : g ∈ F.proj St := h ▸ Subgroup.mem_top g
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := this
    obtain ⟨a, ha, e⟩ := hK _ (mem_Cg0_of_conj hH hne (g := F.cmp W (W.π b)) fun k hk => by
      obtain ⟨a, ha, e⟩ := hK k hk
      refine ⟨_, mul_mem (mul_mem hb ha) (inv_mem hb), ?_⟩
      rw [map_mul, map_mul, map_inv, e, conj_inc])
    exact hg a ha e
  obtain ⟨g, hg⟩ := hmov
  obtain ⟨b, hb, e⟩ : g ∈ H := htop ▸ Subgroup.mem_top g
  exact hg b hb e

/-- An element of `Ec ⋊ ⟨c⟩` conjugating lifts of `K_v` into `St` has `v`-component in `K_v`. -/
theorem cmp_mem_of_conj (hK : ∀ g ∈ Cg v 0, ∃ b ∈ St, W.π b = F.inc W g)
    (hne : F.proj St ≠ ⊤) (hc : ∀ g ∈ Cg v 0, F.e (Inv.cV W.I v (F.e.symm g)) ∈ Cg v 0)
    {x : W.TB} (hx : ∀ g ∈ Cg v 0, ∃ b, W.π b = F.inc W g ∧ x⁻¹ * Tw.inl b * x ∈ St.map Tw.inl) :
    F.cmp W (W.π x.g) ∈ Cg v 0 := by
  have key : ∀ g ∈ Cg v 0, ∃ b, W.π b = F.inc W g ∧ x⁻¹.g * ap x.b b * x⁻¹.g⁻¹ ∈ St := fun g hg => by
    obtain ⟨b, hb, h⟩ := hx g hg
    have := W.conj_inl x⁻¹ b
    rw [inv_inv] at this
    rw [this, Tw.inl_mem_map] at h
    exact ⟨b, hb, h⟩
  obtain ⟨g, _ | _⟩ := x
  · refine inv_mem_iff.1 (mem_Cg0_of_conj (le_proj hK) hne fun k hk => ?_)
    rw [inv_inv]
    obtain ⟨b, hb, h⟩ := key k hk
    change g⁻¹ * b * g⁻¹⁻¹ ∈ St at h
    have := mem_proj (F := F) h
    simpa [hb] using this
  · have h3 : F.cmp W (W.cA (W.π g)) ∈ Cg v 0 := inv_mem_iff.1
      (mem_Cg0_of_conj (le_proj hK) hne fun k hk => by
    rw [inv_inv]
    obtain ⟨b, hb, h⟩ := key _ (hc k hk)
    change W.cEc g⁻¹ * W.cEc b * (W.cEc g⁻¹)⁻¹ ∈ St at h
    rw [← map_inv, inv_inv, ← map_mul, ← map_mul] at h
    have h1 : F.cmp W (W.cA (W.π (g⁻¹ * b * g))) ∈ F.proj St := W.π_cEc _ ▸ mem_proj (F := F) h
    have h2 : W.cA (W.π (g⁻¹ * b * g)) = (W.cA (W.π g))⁻¹ * F.inc W k * W.cA (W.π g) := by
      have : W.π (g⁻¹ * b * g) = W.cA ((W.cA (W.π g))⁻¹ * F.inc W k * W.cA (W.π g)) := by
        rw [map_mul W.cA, map_mul W.cA, map_inv W.cA, W.cA_cA, cA_inc, ← hb, map_mul, map_mul,
          map_inv]
      rw [this, W.cA_cA]
    rw [h2] at h1
    simpa using h1)
    have h4 := hc _ h3
    rwa [← cmp_cA, W.cA_cA] at h4

end Frame

end

end LayerExclusion.L
end
