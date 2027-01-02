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

public import ThinPart.Shared.Tm.Dat
public import ThinPart.Shared.Tm.Calib

@[expose] public section

set_option linter.all false

set_option autoImplicit false
set_option linter.all false

namespace Shared.Tm

open Module Finset Real OrbitGeom.Tor
open OrbitGeom.Tor (pure)
open scoped Classical

noncomputable section

open NumberField AddSubgroup Shared.Torus

section gen
variable {G M N N' X : Type} [Group G] [Fintype G] [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] [AddCommGroup N] [AddCommGroup N'] [MulAction G X] [Fintype X]

/-- Sums of pure tensors `z ⊗ m` with `z ∈ Z` and `m ∈ P`. -/
def gten (Z : AddSubgroup (X → ℤ)) (P : AddSubgroup N) : AddSubgroup (X → N) :=
  closure {f | ∃ z ∈ Z, ∃ m ∈ P, f = pure z m}

theorem pure_mem_gten {Z : AddSubgroup (X → ℤ)} {P : AddSubgroup N} {z : X → ℤ} {m : N}
    (hz : z ∈ Z) (hm : m ∈ P) : pure z m ∈ gten Z P := subset_closure ⟨z, hz, m, hm, rfl⟩

theorem gten_le {Z : AddSubgroup (X → ℤ)} {P : AddSubgroup N} {W : AddSubgroup (X → N)}
    (h : ∀ z ∈ Z, ∀ m ∈ P, pure z m ∈ W) : gten Z P ≤ W :=
  (closure_le _).2 fun _ ⟨z, hz, m, hm, e⟩ => e ▸ h z hz m hm

theorem nrm_mem_gten {Z : AddSubgroup (X → ℤ)} {P : AddSubgroup N} {a : Act G N}
    (hZ : Stb G Z) (hP : a.Stable P) {f : X → N} (hf : f ∈ gten Z P) :
    (a.diag X).nrm ⊤ f ∈ gten Z P := by
  rw [Act.nrm_app]
  refine sum_mem fun g _ => gten_le (W := (gten Z P).comap (a.diag X g)) (fun z hz m hm => ?_) hf
  have : a.diag X g (pure z m) = pure (ga (g : G) z) (a g m) := funext fun x => map_zsmul (a g : N →+ N) (z ((g : G)⁻¹ • x)) m
  change a.diag X g (pure z m) ∈ gten Z P
  rw [this]; exact pure_mem_gten (hZ _ _ hz) (hP _ _ hm)

theorem exists_lift_gten {Z : AddSubgroup (X → ℤ)} {P : AddSubgroup N} (j : M →+ N')
    (l : N →+ N') (h : ∀ m, ∃ x ∈ P, l x = j m) {f : X → M} (hf : f ∈ ten Z M) :
    ∃ g ∈ gten Z P, tmap l g = tmap j f :=
  ten_ind (fun f => ∃ g ∈ gten Z P, tmap l g = tmap j f) ⟨0, zero_mem _, by simp⟩
    (fun z hz m => by
      obtain ⟨x, hx, e⟩ := h m
      exact ⟨_, pure_mem_gten hz hx, funext fun i => by simp [tmap_app, OrbitGeom.Tor.pure, e]⟩)
    (fun _ _ ⟨g, hg, e⟩ ⟨g', hg', e'⟩ => ⟨g + g', add_mem hg hg', by rw [map_add, map_add, e, e']⟩)
    hf

theorem tmap_nrm' {b : Act G N} {c : Act G N'} {l : N →+ N'} (hl : Hom b c l) (f : X → N) :
    tmap l ((b.diag X).nrm ⊤ f) = (c.diag X).nrm ⊤ (tmap l f) := by
  rw [Act.nrm_app, Act.nrm_app, map_sum]
  exact sum_congr rfl fun g _ => funext fun x => hl g _

/-- A norm of an invariant tensor lifts to a norm in `gten`. -/
theorem exists_nrm_gten {Z : AddSubgroup (X → ℤ)} {P : AddSubgroup N} {a : Act G M}
    {b : Act G N} {c : Act G N'} {j j' : M →+ N'} {l : N →+ N'} (hj : Hom a c j)
    (hl : Hom b c l) (h : ∀ m, ∃ x ∈ P, l x = j' m) {f : X → M} (hf : f ∈ tinv a Z)
    (e : tmap j' f = tmap j f) :
    ∃ g ∈ gten Z P, tmap l ((b.diag X).nrm ⊤ g) = Fintype.card G • tmap j f := by
  obtain ⟨g, hg, e'⟩ := exists_lift_gten j' l h hf.1
  refine ⟨g, hg, ?_⟩
  rw [tmap_nrm' hl, e', e, ← tmap_nrm' hj,
    (a.diag X).nrm_of_mem hf.2, card_top_eq, map_nsmul]

/-- Representatives of distinct cosets. -/
theorem exists_reps_sep {A : Type} [AddCommGroup A] {S T : AddSubgroup A}
    (h : T.relIndex S ≠ 0) : ∃ r : Fin (T.relIndex S) → A, (∀ i, r i ∈ S) ∧
      ∀ i j, r i - r j ∈ T → i = j := by
  have : Finite (S ⧸ T.addSubgroupOf S) := Nat.finite_of_card_ne_zero h
  let e := Finite.equivFin (S ⧸ T.addSubgroupOf S)
  refine ⟨fun i => ((e.symm i).out : S), fun i => ((e.symm i).out : S).2, fun i j hij => ?_⟩
  apply e.symm.injective
  rw [← QuotientAddGroup.out_eq' (e.symm i), ← QuotientAddGroup.out_eq' (e.symm j), eq_comm,
    QuotientAddGroup.eq]
  rw [sub_eq_neg_add] at hij; exact hij

end gen

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [IsGalois k L]

/-- The index of a coordinate. -/
def ix (T : Datum k L) (i : Fin T.m) : Ix T := i

variable (T : Datum k L) in
/-- The `i`-th relation. -/
def rel {M : Type} [AddCommGroup M] (i : Fin T.m) : (Ix T → M) →+ M :=
  AddMonoidHom.mk' (fun f => ∑ j : Fin T.m, T.K i j • f (ix T j)) fun f g => by
    simp only [Pi.add_apply, smul_add, sum_add_distrib]

variable (T : Datum k L) in
/-- The families killed by the relations `K`. -/
def relK (M : Type) [AddCommGroup M] : AddSubgroup (Ix T → M) := ⨅ i, (rel T i).ker

variable {T : Datum k L}

theorem rel_app {M : Type} [AddCommGroup M] (i : Fin T.m) (f : Ix T → M) :
    rel T i f = ∑ j : Fin T.m, T.K i j • f (ix T j) := rfl

theorem mem_relK {M : Type} [AddCommGroup M] {f : Ix T → M} :
    f ∈ relK T M ↔ ∀ i, rel T i f = 0 := mem_iInf

theorem rel_tmap {M N : Type} [AddCommGroup M] [AddCommGroup N] (l : M →+ N) (f : Ix T → M)
    (i : Fin T.m) : rel T i (tmap l f) = l (rel T i f) := by
  simp only [rel_app, map_sum, map_zsmul, tmap_app]

theorem relK_map {M N : Type} [AddCommGroup M] [AddCommGroup N] (l : M →+ N) {f : Ix T → M}
    (hf : f ∈ relK T M) : tmap l f ∈ relK T N :=
  mem_relK.2 fun i => by rw [rel_tmap, mem_relK.1 hf i, map_zero]

theorem relK_of_map {M N : Type} [AddCommGroup M] [AddCommGroup N] {l : M →+ N}
    (hl : Function.Injective l) {f : Ix T → M} (hf : tmap l f ∈ relK T N) : f ∈ relK T M :=
  mem_relK.2 fun i => hl (by rw [← rel_tmap, mem_relK.1 hf i, map_zero])

theorem mem_lat_of_relK {y : Ix T → ℤ} (hy : y ∈ relK T ℤ) : y ∈ lat T :=
  funext fun i => mem_relK.1 hy i

theorem pure_mem_relK {M : Type} [AddCommGroup M] {z : Ix T → ℤ} (hz : z ∈ lat T) (m : M) :
    pure z m ∈ relK T M := mem_relK.2 fun i => by
  have : ∑ j : Fin T.m, T.K i j * z (ix T j) = 0 := congrFun (mem_lat.1 hz) i
  simp only [rel_app, OrbitGeom.Tor.pure, smul_smul, ← sum_smul, this, zero_smul]

theorem mem_ten_lat {M : Type} [AddCommGroup M] {f : Ix T → M} (hf : f ∈ relK T M) :
    f ∈ ten (lat T) M := fun l => mem_lat_of_relK (relK_map l hf)

variable (T) in
/-- The points of the torus, written additively. -/
def pts : AddSubgroup (Ix T → Fld L) := ((gact k L).diag (Ix T)).inv ⊓ relK T (Fld L)

/-- The multiplicative form of a family. -/
def mul (f : Ix T → Fld L) : Fin T.m → Lˣ := fun i => (f i).toMul

theorem isPt_iff (f : Ix T → Fld L) : T.IsPt (mul f) ↔ f ∈ pts T := by
  refine and_congr ⟨fun h g _ => funext fun i => Fld.ext' ?_, fun h g i => ?_⟩ ?_
  · have := h g (g⁻¹ • i)
    rw [show T.π g (g⁻¹ • i) = i from smul_inv_smul g i] at this
    exact this.symm
  · have := congrArg Fld.val (congrFun (h g trivial) (g • ix T i))
    rw [Act.diag_app, inv_smul_smul] at this
    exact this.symm
  change _ ↔ f ∈ relK T (Fld L)
  rw [mem_relK]
  refine forall_congr' fun i => ?_
  rw [← Additive.toMul.injective.eq_iff, rel_app, toMul_sum]; rfl

theorem nrm_mem_pts {n : ℕ} (hT : T.Valid n) {P : AddSubgroup (Fld L)}
    (hP : (gact k L).Stable P) {g : Ix T → Fld L} (hg : g ∈ gten (lat T) P) :
    ((gact k L).diag (Ix T)).nrm ⊤ g ∈ pts T ∧ ∀ i, ((gact k L).diag (Ix T)).nrm ⊤ g i ∈ P := by
  have h := nrm_mem_gten (stb_lat hT) hP hg
  exact ⟨⟨Act.nrm_mem _ _ _, gten_le (fun z hz m _ => pure_mem_relK hz m) h⟩, fun i =>
    gten_le (W := P.comap (Pi.evalAddMonoidHom (fun _ => Fld L) i))
      (fun z _ m hm => zsmul_mem hm _) h⟩

theorem tmap_inv {M : Type} [AddCommGroup M] {c : Act (L ≃ₐ[k] L) M} {l : Fld L →+ M}
    (hl : Hom (gact k L) c l) {f : Ix T → Fld L} (hf : f ∈ pts T) :
    tmap l f ∈ (c.diag (Ix T)).inv := fun g hg => by
  conv_rhs => rw [← hf.1 g hg]
  exact funext fun x => (hl g _).symm

theorem mem_tinv_of_pts {M N : Type} [AddCommGroup M] [AddCommGroup N] {a : Act (L ≃ₐ[k] L) M}
    {c : Act (L ≃ₐ[k] L) N} {j : M →+ N} {l : Fld L →+ N} (hj : Hom a c j)
    (hinj : Function.Injective j) (hl : Hom (gact k L) c l) {f : Ix T → Fld L} (hf : f ∈ pts T)
    {d : Ix T → M} (e : tmap j d = tmap l f) : d ∈ tinv a (lat T) := by
  refine ⟨mem_ten_lat (relK_of_map hinj (e ▸ relK_map l hf.2)), fun g hg => ?_⟩
  refine funext fun x => hinj ?_
  have := congrFun (tmap_inv hl hf g hg) x
  rw [← e] at this
  exact (hj g _).trans this

/-! ### Divisors -/

theorem split_of_free {w : Pr L} (h : Free' k w) : Split k w := fun g hg => by
  by_contra hn
  push Not at hn
  refine hg (h g ((psm g w).isMaximal.eq_of_le w.isPrime.ne_top fun x hx => ?_))
  rw [psm_asIdeal, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa using hn _ hx

section div
variable {ι : Type} [Fintype ι] (F : OrbitGeom.Tor.Fam k L ι)

/-- The divisor attached to a tensor. -/
def toDiv : (Ix T → ι → (L ≃ₐ[k] L) → ℤ) →+ Div L T.m :=
  AddMonoidHom.mk' (fun d w => if h : ∃ q, F.pr q = w then
      fun i => d (ix T i) h.choose.1 h.choose.2 else 0)
    fun d d' => by
      ext w i
      simp only [Pi.add_apply]; split_ifs <;> simp

theorem toDiv_pr (d : Ix T → ι → (L ≃ₐ[k] L) → ℤ) (q : ι × (L ≃ₐ[k] L)) :
    toDiv F d (F.pr q) = fun i => d (ix T i) q.1 q.2 := by
  have h : ∃ q', F.pr q' = F.pr q := ⟨q, rfl⟩
  simp only [toDiv, AddMonoidHom.mk'_apply, dif_pos h, F.pr_inj h.choose_spec]

theorem toDiv_out (d : Ix T → ι → (L ≃ₐ[k] L) → ℤ) {w : Pr L} (h : w ∉ Set.range F.pr) :
    toDiv F d w = 0 := dif_neg h

theorem divOf_eq {f : Ix T → Fld L} (hf : ∀ i, f i ∈ F.SU) :
    divOf (mul f) = toDiv F (tmap F.dv f) := by
  ext1 w
  by_cases h : w ∈ Set.range F.pr
  · obtain ⟨q, rfl⟩ := h; rw [toDiv_pr]; rfl
  · rw [toDiv_out F _ h]; exact funext fun i => F.mem_SU.1 (hf _) w h

theorem of_divOf_eq {f : Ix T → Fld L} {d : Ix T → ι → (L ≃ₐ[k] L) → ℤ}
    (h : divOf (mul f) = toDiv F d) : (∀ i, f i ∈ F.SU) ∧ tmap F.dv f = d := by
  refine ⟨fun i => F.mem_SU.2 fun w hw => ?_, ?_⟩
  · exact congrFun (h ▸ toDiv_out F d hw : divOf (mul f) w = 0) i
  · ext i q g
    have := congrFun (congrFun h (F.pr (q, g))) i
    rwa [toDiv_pr] at this

variable {F} (hF : F.Full)

theorem mem_lo_of_pts {f : Ix T → Fld L} (hf : f ∈ pts T) (hS : ∀ i, f i ∈ F.SU) :
    tmap F.dv f ∈ (F.dev hF).emb.lo (lat T) :=
  ⟨fun i => ⟨F.dv (f i), f i, hS i, rfl⟩,
    mem_tinv_of_pts (F.dev hF).emb.hom (F.dev hF).emb.inj F.dv_hom hf rfl, rfl⟩

include hF in
theorem divOK_toDiv {n : ℕ} (hT : T.Valid n) {B : Finset (Pr L)}
    (hB : ∀ q, F.pr q ∉ B ∧ (Ideal.absNorm (F.pr q).asIdeal).Prime)
    {d : Ix T → ι → (L ≃ₐ[k] L) → ℤ} (hd : d ∈ up (L ≃ₐ[k] L) ι (lat₁ T)) :
    T.DivOK B (toDiv F d) := by
  refine ⟨fun w => ?_, fun w hw => ?_, ?_⟩
  · by_cases h : w ∈ Set.range F.pr
    · obtain ⟨⟨q, g⟩, rfl⟩ := h
      rw [toDiv_pr]
      rw [← ext1_ev hd.2]
      exact stb_lat₁ hT g _ (ev_mem hd.1 q)
    · rw [toDiv_out F _ h]; exact (lat₁ T).zero_mem
  · by_cases h : w ∈ Set.range F.pr
    · obtain ⟨q, rfl⟩ := h; exact ⟨(hB q).1, split_of_free (F.free_pr q), (hB q).2⟩
    · exact absurd (toDiv_out F d h) hw
  · set E := (F.dev hF).emb
    obtain ⟨g, hg, e⟩ := exists_nrm_gten (P := F.SU) E.hom F.dv_hom
      (fun m => let ⟨x, hx, e⟩ := (m : (F.SU.map F.dv)).2; ⟨x, hx, e⟩)
      (E.hom_back.tinv_mem (tinv_mono _ lat₁_le hd)) rfl
    refine ⟨Fintype.card (L ≃ₐ[k] L) * E.j.range.index, mul (((gact k L).diag (Ix T)).nrm ⊤ g),
      Nat.mul_pos Fintype.card_pos E.fin.bot_lt, (isPt_iff _).2 (nrm_mem_pts hT F.stable_SU hg).1,
      ?_⟩
    rw [divOf_eq F (nrm_mem_pts hT F.stable_SU hg).2, e,
      show tmap E.j (tmap E.back d) = E.j.range.index • d from funext fun i => E.j_back _,
      smul_smul, map_nsmul]

end div


/-! ### Logarithms -/

theorem hom_wlH : Hom (gact k L) (pact _ _ ℝ) wlH := fun g x => wlog_gact g x 0

/-- The extra coordinate as a homomorphism. -/
def uextH {K : Type} [Field K] [NumberField K] : (InfinitePlace K → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ => ℤ) (w0 K)

theorem uext_act (g : L ≃ₐ[k] L) (c : InfinitePlace L → ℤ) :
    uext ((urz k L).a g c) = uext c := by
  have e : wlog (uval L ((urz k L).a g c)) (uext ((urz k L).a g c)) =
      wlog (gact k L g (uval L c)) (uext c) := by
    rw [← urz_e (k := k), (urz k L).hom, urz_e, wlog_gact]
  have := congrArg (fun v => ∑ w, v w) e
  simp only [sum_wlog (uval_mem _), sum_wlog (gact_stable_ofU g _ (uval_mem c))] at this
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.2 finrank_pos.ne') this

theorem uext_eq_zero {n : ℕ} (hT : T.Valid n) {f : Ix T → InfinitePlace L → ℤ}
    (hf : f ∈ tinv (urz k L).a (lat T)) (i : Ix T) : uext (f i) = 0 := by
  refine congrFun (aniso_lat hT _ (hf.1 uextH) fun g => ?_) i
  conv_rhs => rw [← hf.2 g trivial]
  rw [ctr_diag]
  exact congrArg _ (funext fun j => (uext_act g (f j)).symm)

theorem exists_pts_of_tinv {n : ℕ} (hT : T.Valid n) {f : Ix T → InfinitePlace L → ℤ}
    (hf : f ∈ tinv (urz k L).a (lat T)) : ∃ x ∈ pts T,
      tmap wlH x = Fintype.card (L ≃ₐ[k] L) • tmap (urz k L).e f := by
  obtain ⟨g, hg, e⟩ := exists_nrm_gten (j' := wlH.comp (uval L)) (urz k L).hom hom_wlH
    (fun c => ⟨_, uval_mem c, rfl⟩) hf (funext fun i => by
      rw [tmap_app, tmap_app, urz_e, uext_eq_zero hT hf]; rfl)
  exact ⟨_, (nrm_mem_pts hT gact_stable_ofU hg).1, e⟩

theorem exists_tinv_of_pts {x : Ix T → Fld L} (hx : x ∈ pts T) (hu : ∀ i, x i ∈ ofU.range) :
    ∃ f ∈ tinv (urz k L).a (lat T), tmap (urz k L).e f = tmap wlH x := by
  choose f _ hf using fun i => exists_uval (hu i) 0
  have e : tmap (urz k L).e f = tmap wlH x := funext hf
  exact ⟨f, mem_tinv_of_pts (urz k L).hom (urz k L).emb.inj hom_wlH hx e, e⟩

variable (T) in
/-- Unweighted logarithms at the embeddings. -/
def toLog : (Ix T → InfinitePlace L → ℝ) →ₗ[ℝ] LogVec L T.m where
  toFun v τ i := v (ix T i) (.mk τ) / (InfinitePlace.mk τ).mult
  map_add' _ _ := by ext; simp [add_div]
  map_smul' _ _ := by ext; simp [mul_div_assoc]

theorem toLog_app (v : Ix T → InfinitePlace L → ℝ) (τ : L →+* ℂ) (i : Fin T.m) :
    toLog T v τ i = v (ix T i) (.mk τ) / (InfinitePlace.mk τ).mult := rfl

theorem toLog_wlH (x : Ix T → Fld L) : toLog T (tmap wlH x) = logOf (mul x) := by
  ext τ i
  rw [toLog_app, div_eq_iff (Nat.cast_ne_zero.2 (InfinitePlace.mult_pos).ne')]
  change _ * (log ‖τ (x i).val‖ + ((0 : ℤ) : ℝ)) = _
  rw [Int.cast_zero, add_zero, mul_comm]; rfl

theorem app_eq_toLog (v : Ix T → InfinitePlace L → ℝ) (i : Fin T.m) (w : InfinitePlace L) :
    v (ix T i) w = w.mult * toLog T v w.embedding i := by
  rw [toLog_app, InfinitePlace.mk_embedding,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 w.mult_pos.ne')]

theorem rsp_le {n : ℕ} (hT : T.Valid n) :
    rsp (L ≃ₐ[k] L) (InfinitePlace L) (lat T) ≤ T.logSpace.comap (toLog T) := by
  rw [← (urz k L).spn_eq (stb_lat hT)]
  refine spn_le fun f hf => mem_spn_of_nsmul (n := Fintype.card (L ≃ₐ[k] L))
    Fintype.card_ne_zero ?_
  obtain ⟨x, hx, e⟩ := exists_pts_of_tinv hT hf
  rw [← e, Submodule.mem_comap, toLog_wlH]
  exact Submodule.subset_span ⟨_, (isPt_iff x).2 hx, rfl⟩

end

end Shared.Tm
