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

public import FunctionFieldKernel.Concrete.Base
public import FunctionFieldKernel.Endgame.Main
public import FunctionFieldKernel.Endgame.Supply

/-!
# The endgame in the internal setting
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace Concrete

open KernelCore IsDedekindDomain

noncomputable section

variable {Z : Setup}

theorem one_le_norm {I : Ideal (OInt Z.k)} (hI : I ≠ ⊥) : (1 : ℝ) ≤ Ideal.absNorm I :=
  Nat.one_le_cast.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))

theorem raise (hC : CongApi Z) (l : Z.Lev) (Q : Finset Z.Out) : ∃ a d : ℝ, ∀ n : ℕ,
    ∃ l' : Z.Lev, (∀ v : Z.Out, expo v.1 l.1 ≤ expo v.1 l'.1) ∧
      (∀ v ∈ Q, n ≤ expo v.1 l'.1) ∧ logLev l' ≤ a + d * n := by
  classical
  let T : Finset (Place Z.k) := Q.image Subtype.val
  have hT : prodV T ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun w _ => w.ne_bot
  refine ⟨logLev l, Real.log (Ideal.absNorm (prodV T)), fun n => ?_⟩
  obtain ⟨l', e, h1, h2⟩ := hC.exists_pow l T n fun v hv => by
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hv; exact w.2
  refine ⟨l', fun v => ?_, fun v hv => ?_, le_of_eq ?_⟩
  · by_cases h : v.1 ∈ T
    · rw [h1 _ h]; exact Nat.le_add_right _ _
    · rw [h2 _ h]
  · rw [h1 _ (Finset.mem_image_of_mem _ hv)]; exact Nat.le_add_left _ _
  · rw [logLev, logLev, levSize, levSize, absNm, absNm, e, map_mul, map_pow, Nat.cast_mul,
      Nat.cast_pow, Real.log_mul (by linarith [one_le_norm l.2.1])
        (pow_ne_zero _ (by linarith [one_le_norm hT])), Real.log_pow]
    ring

/-- The index of `K(l)` in `K` is at most the index of `Γ(l)` in `Γ`. -/
theorem relIndex_le (hC : CongApi Z) {X : Completion Z} (hX : X.Api) (l : Z.Lev) :
    (Kl hC X l).relIndex (K0 hC X) ≠ 0 ∧ (Kl hC X l).relIndex (K0 hC X) ≤ (Z.cong l).index := by
  have : (Z.cong l).FiniteIndex := (hX.cong_subgroup l).2.1
  let f : Z.Gamma → K0 hC X := fun g => ⟨X.θ (X.ι g), mem_K0.2 ((hX.mem_gamma g).1 g.2)⟩
  have hf : ∀ g h : Z.Gamma, (f g : K0 hC X ⧸ (Kl hC X l).subgroupOf (K0 hC X)) = f h ↔
      (g : Z.Gamma ⧸ Z.cong l) = h := fun g h => by
    rw [QuotientGroup.eq, QuotientGroup.eq, hX.mem_cong l, ← mem_Kl (hC := hC)]
    simp [f, Subgroup.mem_subgroupOf, Completion.ofG]
  let φ : Z.Gamma ⧸ Z.cong l → K0 hC X ⧸ (Kl hC X l).subgroupOf (K0 hC X) :=
    Quotient.lift (fun g => (f g : K0 hC X ⧸ _)) fun g h hgh =>
      (hf g h).2 (Quotient.sound hgh)
  have hs : Function.Surjective φ := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨e, he⟩ := X.surjective_θ x
      have heK : e ∈ X.preK := by rw [Completion.preK, Set.mem_preimage, he]; exact mem_K0.1 x.2
      have hU : IsOpen {y : X.E | (X.θ e)⁻¹ * X.θ y ∈ Kl hC X l} :=
        (isOpen_Kl l).preimage (continuous_const.mul X.continuous_θ)
      obtain ⟨_, hy, g, rfl⟩ := mem_closure_iff.1 (hX.dense heK) _ hU (by simp)
      refine ⟨g, QuotientGroup.eq.2 ?_⟩
      rw [Subgroup.mem_subgroupOf]
      change (X.θ (X.ι g))⁻¹ * x ∈ Kl hC X l
      have := inv_mem (show (X.θ e)⁻¹ * X.θ (X.ι g) ∈ Kl hC X l from hy)
      rwa [_root_.mul_inv_rev, inv_inv, he] at this
  have := Finite.of_surjective φ hs
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_surjective φ hs⟩

/-- The local model at a split place. -/
def model (hC : CongApi Z) {v : Place Z.k} (M : MatModel Z v) :
    Layers.Model (Z.Gv v) (Kloc hC v) where
  F := Kv v
  odd := LocalGroup.unit_two (rc_ne v)
  e := M.e
  mem_K n g := (M.mem_K n g).trans mem_Kloc.symm

theorem shal {v : Place Z.k} (M : MatModel Z v) (s : Z.Gamma)
    (hs : Z.InK v 0 (Z.toLoc v s)) (h : Shallow v s) : LocalGroup.Shal (M.e (Z.toLoc v s)) := by
  refine (LocalGroup.shal_iff_unitSq v (oddRes v) (t := (s : Z.G).tr)
    ((M.mem_K 0 _).2 hs) ?_).2 h
  have h1 := M.trace (Z.toLoc v s).val
  rw [← M.e_eq, Matrix.trace_fin_two] at h1
  refine h1.trans ?_
  change 2 * algebraMap Z.k (Kv v) _ = algebraMap Z.k (Kv v) (2 * _)
  rw [map_mul, map_ofNat]

variable (B : Fixed Z)

theorem out_of_adm {v : Place Z.k} (h : B.Adm v) : v ∉ Z.S := fun h' => h.1 (B.S_sub h')

theorem split_of_adm {v : Place Z.k} (h : B.Adm v) : ¬ Z.Ram v :=
  fun h' => h.1 (B.q₀_sub v (B.ram_sub v h')).1

variable {B}

/-- The matrix model at an admissible place. -/
def mm (hO : OrderApi Z) {v : Place Z.k} (hv : B.Adm v) : MatModel Z v :=
  (hO.model v (split_of_adm B hv)).some

open Classical in
/-- The places of `Q` as places of `k`. -/
def pl (Q : Finset Z.Out) : Finset (Place Z.k) := Q.image Subtype.val

theorem mem_pl {Q : Finset Z.Out} {v : Z.Out} : v.1 ∈ pl Q ↔ v ∈ Q := by
  classical
  exact Finset.mem_image.trans ⟨fun ⟨_, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨v, h, rfl⟩⟩

theorem adm_spec {m : ℕ} (hm : B.r < m) {Q : Finset Z.Out} (hQ : B.AdmSet m (pl Q)) :
    Q.Nonempty ∧ ∀ v ∈ Q, B.Adm v.1 := by
  refine ⟨Finset.card_pos.1 ?_, fun v hv => hQ.2.1 _ (mem_pl.2 hv)⟩
  have h := hQ.1
  rw [pl] at h
  classical
  have := Finset.card_image_le (s := Q) (f := Subtype.val)
  omega

theorem moving (hD : MovingSet B) {m : ℕ} (hm : B.r < m) {X : Completion Z} {N : Subgroup X.E}
    (hN : X.IsLayer N) (hc : ¬ X.Central N) (Mov : Set Z.Out)
    (h5 : ∀ v : Z.Out, B.Adm v.1 → v ∉ Mov → ∀ g, ∃ e, X.θ e = X.incl v g ∧
      ∀ c ∈ X.C, e * c * e⁻¹ * c⁻¹ ∈ N) (V₀ : Finset Z.Out) :
    ∃ Q, B.AdmSet m (pl Q) ∧ ∀ v ∈ Q, v ∈ Mov ∧ v ∉ V₀ := by
  classical
  obtain ⟨Qv, hQ, h⟩ := hD X N hN hc {v | ∃ hv : v ∉ Z.S, ⟨v, hv⟩ ∈ Mov}
    (fun v hv hn => ⟨out_of_adm B hv, split_of_adm B hv, h5 ⟨v, out_of_adm B hv⟩ hv
      fun h => hn ⟨_, h⟩⟩) m hm.le (pl V₀)
  refine ⟨Qv.subtype (· ∉ Z.S), ?_, fun v hv => ?_⟩
  · convert hQ using 1
    ext v
    exact ⟨fun h => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h; exact Finset.mem_subtype.1 hw,
      fun h => mem_pl (v := ⟨v, out_of_adm B (hQ.2.1 v h)⟩).2 (Finset.mem_subtype.2 h)⟩
  · obtain ⟨⟨_, h6⟩, h7⟩ := h v (Finset.mem_subtype.1 hv)
    exact ⟨h6, fun h8 => h7 (mem_pl.2 h8)⟩

theorem good (hO : OrderApi Z) (hC : CongApi Z) {X : Completion Z} (hX : X.Api) {m : ℕ}
    (hm : B.r < m) {Q : Finset Z.Out} (hQ : B.AdmSet m (pl Q)) {l : Z.Lev} {t : Z.Gamma}
    (ht : t ∈ GoodSet (pl Q) l) :
    (∀ v : Z.Out, X.comp v (X.θ (X.ι t)) ∈ Kloc hC v.1 (expo v.1 l.1)) ∧
      ∃ s : Z.Gamma, Commute s t ∧ ∃ v, ∃ hv : v ∈ Q,
        LocalGroup.Shal ((model hC (mm hO ((adm_spec hm hQ).2 v hv))).e (X.comp v (X.θ (X.ι s)))) := by
  classical
  obtain ⟨h1, s, hs, v, hv, hsh⟩ := ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
  refine ⟨fun v => mem_Kloc.2 ((hX.mem_cong l t).1 h1 v), s, hs.symm, w, hw, ?_⟩
  change LocalGroup.Shal ((mm hO _).e (X.comp w (X.θ (X.ι s))))
  rw [X.θ_ι]
  have := (hX.mem_gamma s).1 s.2 w
  rw [X.θ_ι] at this
  exact shal _ s this hsh

/-- The abstract system attached to a completion. -/
def sys (hO : OrderApi Z) (hC : CongApi Z) (hD : DetectApi Z) (B : Fixed Z) {m : ℕ}
    (hm : B.r < m) {V : Type} [MulAction Z.Gamma V] (M : Crit.Model Z.Gamma V)
    (hS : ∀ Qv, B.AdmSet m Qv → SupplyFor M Qv) (X : Completion Z) (hX : X.Api) :
    Layers.Sys where
  X := { A := X.A, E := X.E, θ := X.θ, surjective_θ := X.surjective_θ,
         compact_C := hX.compact_C, basisE := X.basisE }
  topA := X.topA
  cont := X.continuous_θ
  isOpenMap := X.isOpenMap_θ
  V := Z.Out
  Gv v := Z.Gv v.1
  P := ⟨X.comp, X.incl, X.comp_incl, X.comp_incl_ne, X.ext⟩
  K v := Kloc hC v.1
  K_anti v _ _ h _ hg := mem_Kloc.2 (inK_anti h (mem_Kloc.1 hg))
  K_conj v n c hc g hg := (hC.subgroup v.1 n).choose_spec.2 c g (mem_Kloc.1 hc) hg
  Lev := Z.Lev
  ex l v := expo v.1 l.1
  supp l := ⟨(((Ideal.finite_factors l.2.1).preimage
      (Subtype.val_injective (p := (· ∉ Z.S))).injOn)).toFinset, fun v hv =>
    not_not.1 fun h => hv ((Set.Finite.mem_toFinset _).2 ((expo_ne_zero v.1 l.2.1).1 h))⟩
  logSize := logLev
  c₀ := 4
  c₀_nonneg := by norm_num
  idx l := by
    obtain ⟨h1, h2⟩ := relIndex_le hC hX l
    refine ⟨h1, ?_⟩
    rw [logLev, levSize, absNm, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by linarith [one_le_norm l.2.1])]
    exact_mod_cast h2.trans (hX.cong_subgroup l).2.2
  raise := raise hC
  basis U hU := let ⟨l, hl⟩ := (X.basisA U).1 hU; ⟨l, fun x hx => hl fun v => mem_Kloc.1 (hx v)⟩
  isOpen l := by
    convert isOpen_Kl (hC := hC) (X := X) l using 1
    exact Set.ext fun x => (Subgroup.mem_iInf (S := fun v : Z.Out =>
      (Kloc hC v.1 (expo v.1 l.1)).comap (X.comp v))).symm
  Γ := Z.Gamma
  j := X.ι.comp Z.Gamma.subtype
  j_mem g v := mem_Kloc.2 ((hX.mem_gamma g).1 g.2 v)
  dense c hc := hX.dense (mem_K0 (hC := hC).1 (by
    rw [MonoidHom.mem_ker.1 hc]; exact one_mem _))
  adm v := B.Adm v.1
  md _ hv := model hC (mm hO hv)
  admSet Q := B.AdmSet m (pl Q)
  admSet_spec _ := adm_spec hm
  noCentral N h1 h2 h3 h4 := hD.1 X N ⟨h1, h2, h3⟩ fun c hc e => h4 e c hc
  moving _ h1 h2 h3 h4 := moving (hD.2 B) hm ⟨h1, h2, h3⟩ fun h => h4 fun e c hc => h c hc e
  good Q := GoodSet (pl Q)
  good_spec _ hQ _ _ := good hO hC hX hm hQ
  W := V
  M := M
  crit Q hQ := Layers.noCover M (hS _ hQ)

end

end Concrete

/-- **Sections 9 and 10.** The congruence kernel is trivial. -/
theorem Concrete.endgame : Inputs.Contract.Endgame := fun _ _ hO hG _ hD B _ hm _ _ M hS X =>
  (Concrete.sys hO hG.2.2.2.1 hD B hm M hS X (hG.2.2.2.2 X)).ker_eq_bot
