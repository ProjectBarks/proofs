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

public import HomologyGrowth.CheapRebuilding.Repl

@[expose] public section

/-!
# Finite type and Brown's criterion
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {B C : Type} {G : Type} [Group G]

namespace Cx
variable {X Y Z : Cx G}

/-! ### The replacement -/

variable (X) in
/-- Orbits of cells of degree `m + 1`. -/
def Lvl (m : ℕ) : Type := {o : X.A.Orb // X.deg (X.A.out o) = m + 1}

instance {m : ℕ} [Finite X.A.Orb] : Finite (X.Lvl m) :=
  inferInstanceAs (Finite {o : X.A.Orb // _})

def Lvl.rep {m : ℕ} (j : X.Lvl m) : X.B := X.A.out j.1

/-- A choice of resolutions of the stabilizers of the cells of `X`. -/
abbrev Fam (X : Cx G) : Type 1 := ∀ m (j : X.Lvl m), Cx (X.A.stab j.rep)

/-- The induced complex resolving degree `m + 1`. -/
abbrev Fam.P (R : Fam X) (m : ℕ) : Cx G := indC X Lvl.rep (R m) m

theorem stage_ind (hX : X.Good) (finX : X.Fin') {m n : ℕ} (hmn : m < n) {q : Mp Y.B X.B}
    (S : Stage X Y m n q) (R : Fam X) (hR : ∀ j, (R m j).Res (n - m)) :
    ∃ f : Mp (R.P m).B Y.B, (∀ c, Y.d (f c) = f ((R.P m).d c)) ∧ Eqv (R.P m).A Y.A f ∧
      Sh (R.P m).deg Y.deg 0 0 f ∧
      Stage X (cone (R.P m) Y f) (m + 1) n
        (indE X Lvl.rep (R m) ∘ₗ cfst (R.P m) Y + q ∘ₗ csnd (R.P m) Y) := by
  have : Finite X.A.Orb := finX
  have : ∀ j, Finite (R m j).A.Orb := fun j => (hR j).fin
  have : Finite (IndI X Lvl.rep (R m)) := inferInstance
  have hE : ∀ (g : G) (j : X.Lvl m) (o : (R m j).Pos),
      indE X Lvl.rep (R m) (bs (g, ⟨j, o⟩)) = o.aug • bs (X.A.sm g j.rep) := fun g j o => by
    rw [indE, fext_bs, map_smul, Act.L_single]
  have hd : ∀ (g : G) (j : X.Lvl m), X.deg (X.A.sm g j.rep) = m + 1 := fun g j =>
    (hX.inv _ _).trans j.2
  refine stage_succ hX hmn S (ind_good hR) free_isFree free_fin ?_ ?_ (fext_eqv _ _) ?_ ?_
    (ind_E_d hR) ?_ ?_
  · rintro ⟨g, j, o⟩
    have := (hR j).top o.rep
    change o.deg + m - 1 ≤ n - 1
    change o.deg ≤ n - m at this; omega
  · rintro ⟨g, j, o⟩
    have := o.deg_pos; change m ≤ o.deg + m - 1; omega
  · rintro ⟨g, j, o⟩
    change Supp (fun x => X.deg x + 0 = o.deg + m - 1 + 1) (indE X Lvl.rep (R m) (bs (g, ⟨j, o⟩)))
    rw [hE]
    by_cases e : o.deg = 1
    · exact (Supp.single (p := fun x => X.deg x + 0 = o.deg + m - 1 + 1)
        (by rw [hd]; omega) 1).smul _
    · simp only [Pos.aug, ite_eq_right e, zero_smul]; exact Supp.zero
  · rintro ⟨g, j, o⟩
    rw [hE]; exact Supp.smul ((hm_bs X.deg _).cast (hd g j)) _
  · intro b hb
    obtain ⟨c, hc, e⟩ := ind_surj (x := Lvl.rep) (s := m) hR (by omega)
      ⟨X.A.orb b, (hX.deg_out b).trans hb⟩ (X.A.tr b)
    exact ⟨c, hc, by rw [e]; exact congrArg bs (X.A.sm_tr b)⟩
  · intro r hr hmr z hz hdz hE
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmr
    exact ind_ex hR (fun j j' g g' e => Subtype.ext (by
      have := congrArg X.A.orb e
      simpa [Lvl.rep] using this)) (by omega) hz hdz hE

/-- **Replacement**, carrying an invariant `Q` along the construction. -/
theorem exists_repl (hX : X.Good) (aX : X.Aug) (finX : X.Fin') (n : ℕ) (R : Fam X)
    (hR : ∀ m < n, ∀ j, (R m j).Res (n - m)) (Q : Cx G → Prop) (h0 : Q (pt G))
    (hstep : ∀ m < n, ∀ (Y : Cx G) (f : Mp (R.P m).B Y.B), Y.Good → Y.Free → Y.Aug → Y.Fin' →
      Q Y → (∀ c, Y.d (f c) = f ((R.P m).d c)) → Eqv (R.P m).A Y.A f →
      Sh (R.P m).deg Y.deg 0 0 f → Q (cone (R.P m) Y f)) :
    ∃ (Y : Cx G) (q : Mp Y.B X.B), Stage X Y n n q ∧ Q Y := by
  suffices ∀ m ≤ n, ∃ (Y : Cx G) (q : Mp Y.B X.B), Stage X Y m n q ∧ Q Y from this n le_rfl
  intro m
  induction m with
  | zero => exact fun _ => ⟨_, (stage_zero hX aX n).choose, (stage_zero hX aX n).choose_spec, h0⟩
  | succ m ih =>
    intro hm
    obtain ⟨Y, q, S, hQ⟩ := ih (by omega)
    obtain ⟨f, h1, h2, h3, S'⟩ := stage_ind hX finX (by omega) S R (hR m (by omega))
    exact ⟨_, _, S', hstep m (by omega) Y f S.good S.free S.aug S.fin hQ h1 h2 h3⟩

theorem Stage.fib {n : ℕ} {q : Mp Y.B X.B} (S : Stage X Y n n q) : Fib Y X n q :=
  ⟨S.map, S.surj, S.ker⟩

theorem Fib.exAt {n r : ℕ} {q : Mp Y.B X.B} (h : Fib Y X n q) (hY : Y.Good) (hr : r < n)
    (hex : X.ExAt r) : Y.ExAt r := fun z hz hd => by
  obtain ⟨x, hx, e⟩ := hex (q z) (h.map.sh.hm hz) (by rw [h.map.comm_hm hz hr.le, hd, map_zero])
  obtain ⟨y, hy, hdy, -⟩ := PFib.fill (m := n) ⟨h.map, fun r hr _ => h.surj r hr, h.ker⟩ hY
    (r := r + 1) hr ⟨by omega, fun s hs => hz.cast (by omega)⟩ hd hx e.symm (by omega)
  exact ⟨y, hy, hdy⟩

/-! ### Finite type -/

variable (G) in
/-- `G` is of type `FP_∞`. -/
def FP : Prop := ∀ n, ∃ X : Cx G, X.Res n

theorem res_zero : (pt G).Res 0 :=
  ⟨pt_good, fun _ h => absurd rfl h, pt_aug,
    Act.finite_orb _ (fun _ : Unit => ()) fun _ => ⟨(), 1, rfl⟩, fun _ => le_rfl,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem exists_repl' (hX : X.Good) (aX : X.Aug) (finX : X.Fin') (n : ℕ)
    (hst : ∀ b, X.deg b ≠ 0 → X.deg b ≤ n → FP (X.A.stab b)) :
    ∃ (Y : Cx G) (q : Mp Y.B X.B), Stage X Y n n q := by
  have : ∀ m (j : X.Lvl m), ∃ R : Cx (X.A.stab j.rep), m < n → R.Res (n - m) := fun m j => by
    by_cases hm : m < n
    · obtain ⟨R, hR⟩ := hst j.rep (by rw [Lvl.rep, j.2]; omega) (by rw [Lvl.rep, j.2]; omega)
        (n - m)
      exact ⟨R, fun _ => hR⟩
    · exact ⟨pt _, fun h => absurd h hm⟩
  choose R hR using this
  obtain ⟨Y, q, S, -⟩ := exists_repl hX aX finX n R (fun m hm j => hR m j hm) (fun _ => True) trivial
    fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  exact ⟨Y, q, S⟩

theorem Stage.res {n : ℕ} {q : Mp Y.B X.B} (S : Stage X Y n n q) (h : X.Ex n) : Y.Res n :=
  ⟨S.good, S.free, S.aug, S.fin, S.top, fun r hr => S.fib.exAt S.good hr (h r hr)⟩

/-! ### Extending a partial resolution -/

theorem exists_attach (hX : X.Good) (hF : X.Free) (aX : X.Aug) (finX : X.Fin') {m : ℕ}
    (top : X.Top m) (hex : X.Ex m) {J : Type} [Finite J] (att : J → Ch X.B)
    (hatt : ∀ j, X.Hm m (att j) ∧ X.d (att j) = 0)
    (hgen : ∀ z, X.Hm m z → X.d z = 0 →
      z ∈ Submodule.span ℤ {w | ∃ j g, w = X.A.L g (att j)}) :
    ∃ X' : Cx G, X'.Res (m + 1) := by
  have hfix : ∀ j, ∀ g ∈ (⊥ : Subgroup G), X.A.L g (att j) = att j := fun j g hg => by
    rw [Subgroup.mem_bot.1 hg, Act.L_one]
  refine ⟨X.attach m (fun _ => ⊥) att, attach_good hX hatt hfix, attach_free hF fun _ => rfl,
    attach_aug aX, attach_fin finX, ?_, fun r hr => ?_⟩
  · rintro (b | b)
    · exact (top b).trans m.le_succ
    · exact le_rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · exact attach_exAt_of_ne (by omega) (hex r hr)
    · exact attach_exAt hfix hgen

/-- A combination of images of cells of degree `r` lies in the span of the translates of the
images of representatives. -/
theorem mem_span_orb (hX : X.Good) {f : Mp X.B Y.B} (hf : Eqv X.A Y.A f) {r : ℕ} {c : Ch X.B}
    (hc : X.Hm r c) {S : Set (Ch Y.B)}
    (hS : ∀ o g, X.deg (X.A.out o) = r → Y.A.L g (f (bs (X.A.out o))) ∈ S) :
    f c ∈ Submodule.span ℤ S := by
  refine Supp.ind (motive := fun c => f c ∈ Submodule.span ℤ S) hc
    (by rw [map_zero]; exact zero_mem _) (fun c d h h' => by rw [map_add]; exact add_mem h h')
    fun b a hb => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨o, g, rfl⟩ := exists_sm_out b
  rw [hf.bs]; exact hS o g ((hX.inv _ _).symm.trans hb)

/-- **Brown's extension step.** -/
theorem res_succ {m : ℕ} (hC : X.Res m) (hY : Y.Good) (finY : Y.Fin')
    {f : Mp X.B Y.B} {g : Mp Y.B X.B} {h : Mp X.B X.B}
    (hf : X.Map Y m f) (hg : Y.Map X m g) (eh : Eqv X.A X.A h) (sh : Sh X.deg X.deg 1 0 h)
    (hh : ∀ c, Low X.deg m c → X.d (h c) + h (X.d c) = c - g (f c))
    (kill : ∀ z, X.Hm m z → X.d z = 0 → ∃ c, Y.Hm (m + 1) c ∧ Y.d c = f z) :
    ∃ X' : Cx G, X'.Res (m + 1) := by
  have : Finite X.A.Orb := hC.fin
  have : Finite Y.A.Orb := finY
  let φ : Mp X.B X.B := LinearMap.id - g ∘ₗ f - h ∘ₗ X.d
  let ψ : Mp Y.B X.B := g ∘ₗ Y.d
  have hφ : ∀ c, φ c = c - g (f c) - h (X.d c) := fun _ => rfl
  have low : ∀ c, X.Hm m c → Low X.deg m (X.d c) := fun c hc =>
    hC.good.cx.sh.filt.low (hc.low (Nat.lt_succ_self m)) fun _ _ => by omega
  have eφ : Eqv X.A X.A φ := (eqv_id.sub (hg.eqv.comp hf.eqv)).sub (eh.comp hC.good.eqv)
  have eψ : Eqv Y.A X.A ψ := hg.eqv.comp hY.eqv
  have sφ : Sh X.deg X.deg 0 0 φ :=
    ((map_id (X := X) m).sh.sub (hg.comp hf).sh).sub ((sh.comp hC.good.cx.sh).congr rfl)
  let J := {o : X.A.Orb // X.deg (X.A.out o) = m} ⊕ {o : Y.A.Orb // Y.deg (Y.A.out o) = m + 1}
  let att : J → Ch X.B := Sum.elim (fun o => φ (bs (X.A.out o.1))) fun o => ψ (bs (Y.A.out o.1))
  refine exists_attach hC.good hC.free hC.aug hC.fin hC.top hC.ex att ?_ ?_
  · rintro (⟨o, ho⟩ | ⟨o, ho⟩)
    · have hb := (hm_bs X.deg _).cast ho
      refine ⟨sφ.hm hb, ?_⟩
      change X.d (φ _) = 0
      have := hh _ (low _ hb)
      rw [hC.good.cx.sq, map_zero, add_zero] at this
      rw [hφ, map_sub, map_sub, this, hg.comm_hm (hf.sh.hm hb) le_rfl, hf.comm_hm hb le_rfl,
        sub_self]
    · have hb := hY.cx.hm ((hm_bs Y.deg _).cast ho)
      exact ⟨hg.sh.hm hb, by
        change X.d (g _) = 0; rw [hg.comm_hm hb le_rfl, hY.cx.sq, map_zero]⟩
  · intro z hz hd
    obtain ⟨c, hc, e⟩ := kill z hz hd
    have : z = φ z + ψ c := by
      change z = φ z + g (Y.d c)
      rw [hφ, hd, map_zero, e]; abel
    rw [this]
    exact add_mem (mem_span_orb hC.good eφ hz fun o g ho => ⟨.inl ⟨o, ho⟩, g, rfl⟩)
      (mem_span_orb hY eψ hc fun o g ho => ⟨.inr ⟨o, ho⟩, g, rfl⟩)

/-- Extension step when the cycles of `X` die in `Y` through a map into an intermediate
complex `Z`, followed by a map `Z → Y`. -/
theorem res_succ' {m : ℕ} (hC : X.Res m) (hY : Y.Good) (aY : Y.Aug) (finY : Y.Fin')
    (hZ : Z.Good) (aZ : Z.Aug) {f : Mp X.B Z.B} (hf : X.Map Z m f) (of : Over X Z f)
    {i : Mp Z.B Y.B} (hi : Z.Map Y m i) (oi : Over Z Y i)
    (kill : ∀ z, Z.Hm m z → Z.d z = 0 → ∃ c, Y.Hm (m + 1) c ∧ Y.d c = i z)
    {W : Cx G} {q : Mp W.B Y.B} (S : Stage Y W (m + 1) (m + 1) q) :
    ∃ X' : Cx G, X'.Res (m + 1) := by
  obtain ⟨f', hf', of', hq⟩ := exists_lift' hC.good S.good hY hC.free hC.aug S.aug aY
    (S.fib.mono m.le_succ) S.ov (hi.comp hf) (oi.comp of hf)
  obtain ⟨g, hg, og⟩ := exists_cmp S.good hC.good S.free S.aug hC.aug hC.ex
  obtain ⟨h, eh, sh, -, hh⟩ := exists_htpy' hC.good hC.good hC.free hC.aug hC.ex
    (map_id (m - 1)) ((hg.comp hf').mono (Nat.sub_le _ _)) over_id (og.comp of' hf')
  refine res_succ hC S.good S.fin hf' hg eh sh hh fun z hz hd => ?_
  obtain ⟨c, hc, e⟩ := kill (f z) (hf.sh.hm hz) (by rw [hf.comm_hm hz le_rfl, hd, map_zero])
  have hz' := hf'.sh.hm (r' := m) hz
  obtain ⟨y, hy, hdy, -⟩ := PFib.fill (m := m + 1)
    ⟨S.map, fun r hr _ => S.surj r hr, S.ker⟩ S.good (r := m + 1) le_rfl
    ⟨by omega, fun s hs => hz'.cast (by omega)⟩ (by rw [hf'.comm_hm hz le_rfl, hd, map_zero])
    hc (by rw [hq _ (hz.low (by omega)), e]; rfl) (by omega)
  exact ⟨y, hy, hdy⟩

/-- Finite type from an essentially acyclic system of cocompact complexes. -/
theorem fp_of_system (U : Cx G) (hU : U.Good) (aU : U.Aug) {N : ℕ} (eU : U.Ex N)
    (V : ℕ → Cx G) (hV : ∀ k, (V k).Good) (aV : ∀ k, (V k).Aug)
    (finV : ∀ k, (V k).Fin')
    (hst : ∀ k b, (V k).deg b ≠ 0 → FP ((V k).A.stab b))
    (fac : ∀ (C : Cx G) (m : ℕ) (f : Mp C.B U.B), m ≤ N → C.Res m → C.Map U m f → Over C U f →
      ∃ k f', C.Map (V k) m f' ∧ Over C (V k) f')
    (kill : ∀ k m, m < N → ∃ l, ∃ ι : Mp (V k).B (V l).B, (V k).Map (V l) m ι ∧ Over (V k) (V l) ι ∧
      ∀ z, (V k).Hm m z → (V k).d z = 0 → ∃ c, (V l).Hm (m + 1) c ∧ (V l).d c = ι z) :
    ∃ C : Cx G, C.Res N := by
  suffices ∀ n ≤ N, ∃ C : Cx G, C.Res n from this N le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨_, res_zero⟩
  | succ m ih =>
    intro hm
    obtain ⟨C, hC⟩ := ih (by omega)
    obtain ⟨f, hf, of⟩ := exists_cmp hC.good hU hC.free hC.aug aU (n := m)
      fun r hr => eU r (by omega)
    obtain ⟨k, f', hf', of'⟩ := fac C m f (by omega) hC hf of
    obtain ⟨l, ι, hι, oι, hk⟩ := kill k m hm
    obtain ⟨W, q, S⟩ := exists_repl' (hV l) (aV l) (finV l) (m + 1) fun b hb _ => hst l b hb
    exact res_succ' hC (hV l) (aV l) (finV l) (hV k) (aV k) hf' of' hι oι hk S

/-- Brown's criterion for a single complex. -/
theorem fp_of_cx (hX : X.Good) (aX : X.Aug) (finX : X.Fin') {n : ℕ} (hex : X.Ex n)
    (hst : ∀ b, X.deg b ≠ 0 → X.deg b ≤ n → FP (X.A.stab b)) : ∃ Y : Cx G, Y.Res n := by
  obtain ⟨Y, q, S⟩ := exists_repl' hX aX finX n hst
  exact ⟨Y, S.res hex⟩
end Cx

end
end CheapRebuilding
