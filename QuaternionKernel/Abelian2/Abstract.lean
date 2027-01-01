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

public import QuaternionKernel.Ham.Abelian2.Core

/-!
# Proposition 21 over an abstract extension

`θ : E →* A` is a continuous open surjection of topological groups, `K ≤ A` a subgroup with
compact open preimage, and `ι : Γ →* E` a homomorphism with dense image in `θ⁻¹(K)`.
A window at scale `X` consists of an open subgroup `V ≤ K`, normalized by `K` and split as
a product `V = Vin Vout` of two commuting subgroups, such that `Vin` is pro-`l'`.
-/

@[expose] public section

namespace QuaternionKernel.Abelian2

open Subgroup Crit Ham.Abelian2
open scoped Topology

/-- The conclusion of Proposition 20 for one supply of good elements. -/
def CriterionFor {Γ L : Type} [Group Γ] (size : L → ℝ) (good : L → Set Γ) : Prop :=
  ∀ C₁ C₈ C₉ c₁₀ : ℝ, 1 ≤ C₁ → 1 ≤ C₈ → 1 ≤ C₉ → 0 < c₁₀ →
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      ∀ (lev : L) (H : Subgroup Γ) (m : ℕ) (t : Fin m → Test H),
        Admissible size C₁ C₈ C₉ c₁₀ X lev H m t → ¬ Covers (good lev) t

/-- **Conclusion of Proposition 21 on `Γ`.** For large scales no normal subgroup of
polynomial index catches every good element of a level of polynomial size. -/
theorem no_caught {Γ L : Type} [Group Γ] {size : L → ℝ} {good : L → Set Γ}
    (hcrit : CriterionFor size good) {l : ℕ} (hl : l.Prime) {C₁ C₈ : ℝ} (h₁ : 1 ≤ C₁)
    (h₈ : 1 ≤ C₈) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (lev : L) (H : Subgroup Γ), H.Normal → H.FiniteIndex →
      size lev ≤ X ^ C₁ → (H.index : ℝ) ≤ X ^ C₈ → ¬ good lev ⊆ caught l H (width X) := by
  obtain ⟨X₀, hX₀⟩ := hcrit C₁ C₈ (sizeConst l) (decayConst l) h₁ h₈
    (one_le_sizeConst hl) (decayConst_pos hl)
  refine ⟨max X₀ 1, fun X hX lev H hN hF hlev hidx hcov => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hk : 1 ≤ width X := Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 (by linarith))
  obtain ⟨m, t, hm, ht, hc⟩ := exists_family hl H hk
  exact hX₀ X (le_trans (le_max_left _ _) hX) lev H m t
    ⟨hlev, hN, hF, hidx, le_trans (by exact_mod_cast hm) hidx, ht⟩ (hcov.trans hc)

/-- `[Γ(lev)] ≤ Nm(lev)^d ≤ X^(d C₁)`. -/
theorem index_le_rpow {n s X C₁ : ℝ} {d : ℕ} (hX : 0 ≤ X) (hs : 0 ≤ s) (hn : n ≤ s ^ d)
    (hlev : s ≤ X ^ C₁) : n ≤ X ^ (C₁ * d) := by
  rw [Real.rpow_mul hX, Real.rpow_natCast]
  exact hn.trans (pow_le_pow_left₀ hs hlev d)

section Ext

variable {Γ E A : Type} [Group Γ] [Group E] [TopologicalSpace E] [Group A] [TopologicalSpace A]

/-- The standing data: an extension `θ : E →* A` and a dense image of `Γ` in `θ⁻¹(K)`. -/
structure Ext (θ : E →* A) (ι : Γ →* E) (K : Subgroup A) : Prop where
  cont : Continuous θ
  isOpenMap : IsOpenMap θ
  surj : Function.Surjective θ
  compact : IsCompact (K.comap θ : Set E)
  isOpen : IsOpen (K.comap θ : Set E)
  basis : ∀ U ∈ 𝓝 (1 : E), ∃ H : Subgroup E, IsOpen (H : Set E) ∧ (H : Set E) ⊆ U
  mem : ∀ g, θ (ι g) ∈ K
  dense : ∀ c ∈ θ.ker, c ∈ _root_.closure (Set.range ι)

/-- An open subgroup `V ≤ K` normalized by `K` and split into commuting factors `Vin`,
`Vout`, with `Vin` pro-`l'`. -/
structure Split (l : ℕ) (K V Vin Vout : Subgroup A) : Prop where
  le_K : V ≤ K
  isOpen : IsOpen (V : Set A)
  norm : Normalizes K V
  in_le : Vin ≤ V
  out_le : Vout ≤ V
  norm_out : Normalizes V Vout
  norm_in : Normalizes V Vin
  comm : ∀ a ∈ Vin, ∀ b ∈ Vout, Commute a b
  decomp : ∀ x ∈ V, ∃ a ∈ Vin, a⁻¹ * x ∈ Vout
  /-- Neighbourhoods of `1` contain open subgroups of `V`, normalized by `K`, whose
  elements split inside the neighbourhood. -/
  basis : ∀ W : Set A, IsOpen W → (1 : A) ∈ W → ∃ N : Subgroup A, N ≤ V ∧
    IsOpen (N : Set A) ∧ Normalizes K N ∧ ∀ x ∈ N, ∃ a ∈ Vin, a ∈ W ∧ a⁻¹ * x ∈ Vout
  coprime : ∀ N : Subgroup A, IsOpen (N : Set A) → ∀ a ∈ Vin,
    ∃ k : ℕ, k.Coprime l ∧ a ^ k ∈ N

/-- `φ` is a continuous character of `θ⁻¹(Vout)`, fixed by `θ⁻¹(V)` on `ker θ`. -/
def ExtChar (θ : E →* A) (V Vout : Subgroup A) {l : ℕ} (φ : E → ZMod l) : Prop :=
  IsChar (Vout.comap θ) φ ∧
    (∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ u ∈ U, θ u ∈ Vout → φ u = 0) ∧
    ∀ x, θ x ∈ V → ∀ c ∈ θ.ker, φ (x * c * x⁻¹) = φ c

/-- `s` is wide on the kernel. -/
def WideKer (θ : E →* A) (l : ℕ) (V Vout : Subgroup A) (k : ℕ) (s : E) : Prop :=
  ∃ φ : Fin k → E → ZMod l, (∀ i, ExtChar θ V Vout (φ i)) ∧
    JointlyOnto θ.ker fun i c => φ i (s * c * s⁻¹) - φ i c

variable {θ : E →* A} {ι : Γ →* E} {K V Vin Vout : Subgroup A} {l : ℕ}

omit [TopologicalSpace E] [TopologicalSpace A] in
theorem conj_comap {W : Subgroup A} (hW : Normalizes K W) {e x : E} (he : θ e ∈ K)
    (hx : x ∈ W.comap θ) : e * x * e⁻¹ ∈ W.comap θ := by
  rw [mem_comap, map_mul, map_mul, map_inv]; exact hW _ he _ hx

omit [TopologicalSpace E] [TopologicalSpace A] in
theorem ker_le_comap (W : Subgroup A) : θ.ker ≤ W.comap θ := fun c hc => by
  rw [mem_comap, MonoidHom.mem_ker.1 hc]; exact one_mem _

omit [TopologicalSpace E] [TopologicalSpace A] in
theorem inv_mul_mem_comap {W : Subgroup A} {q x : E} :
    q⁻¹ * x ∈ W.comap θ ↔ (θ q)⁻¹ * θ x ∈ W := by rw [mem_comap, map_mul, map_inv]

/-- A character vanishing on a relatively open set vanishes on the trace of an open
subgroup. -/
theorem Ext.exists_open_ker (hE : Ext θ ι K) {S : Set E} (h1 : (1 : E) ∈ S)
    {φ : E → ZMod l} (hφ : ∀ a ∈ S, ∀ b ∈ S, φ (a * b) = φ a + φ b)
    (ho : IsOpen {a : S | φ a = 0}) :
    ∃ U : Subgroup E, IsOpen (U : Set E) ∧ ∀ a ∈ U, a ∈ S → φ a = 0 := by
  have h0 : φ 1 = 0 := by simpa using hφ 1 h1 1 h1
  obtain ⟨W, hW, hWS⟩ := exists_nhds_of_relOpen (p := fun a => φ a = 0) h1 h0 ho
  obtain ⟨U, hU, hUW⟩ := hE.basis W hW
  exact ⟨U, hU, fun a ha => hWS a (hUW ha)⟩

theorem Ext.normal (hE : Ext θ ι K) (hS : Split l K V Vin Vout) :
    ((V.comap θ).comap ι).Normal :=
  ⟨fun _ hx g => by
    change ι (g * _ * g⁻¹) ∈ V.comap θ
    rw [map_mul, map_mul, map_inv]; exact conj_comap hS.norm (hE.mem g) hx⟩

omit [TopologicalSpace E] [TopologicalSpace A] in
/-- The index in `Γ` is at most the index in `K`. -/
theorem index_le_relIndex (hmem : ∀ g, θ (ι g) ∈ K) (hV : V.relIndex K ≠ 0) :
    ((V.comap θ).comap ι).index ≤ V.relIndex K := by
  rw [comap_comap, index_comap]
  exact relIndex_le_of_le_right (by rintro _ ⟨g, rfl⟩; exact hmem g) hV

variable [IsTopologicalGroup E]

theorem Ext.finiteIndex (hE : Ext θ ι K) (hS : Split l K V Vin Vout) :
    ((V.comap θ).comap ι).FiniteIndex := ⟨by
  rw [index_comap]
  exact mt (relIndex_eq_zero_of_le_right (by rintro _ ⟨g, rfl⟩; exact hE.mem g))
    (relIndex_ne_zero_of_isOpen hE.compact (hS.isOpen.preimage hE.cont))⟩

/-- An element that is wide on the kernel is wide for the preimage of `V` in `Γ`. -/
theorem Ext.wide [Fact l.Prime] (hE : Ext θ ι K) (hS : Split l K V Vin Vout) {k : ℕ}
    {s : Γ} (hs : WideKer θ l V Vout k (ι s)) : Wide l ((V.comap θ).comap ι) k s := by
  obtain ⟨φ, hφ, hon⟩ := hs
  let P := V.comap θ
  let B := Vout.comap θ
  let Q := Vin.comap θ
  have hBP : B ≤ P := comap_mono hS.out_le
  have hQP : Q ≤ P := comap_mono hS.in_le
  have hPK : P ≤ K.comap θ := comap_mono hS.le_K
  have hPo : IsOpen (P : Set E) := hS.isOpen.preimage hE.cont
  choose U hU hUφ using fun i => (hφ i).2.1
  have hUo : IsOpen ((P ⊓ ⨅ i, U i : Subgroup E) : Set E) := by
    rw [coe_inf, coe_iInf]; exact hPo.inter (isOpen_iInter_of_finite hU)
  obtain ⟨O, hOU, -, hO, hOn⟩ := exists_core hE.compact hE.isOpen hUo
  have hOP : O ≤ P := hOU.trans inf_le_left
  obtain ⟨N, -, hN, hNn, hNs⟩ := hS.basis _ (hE.isOpenMap _ hO) ⟨1, one_mem _, map_one _⟩
  let M : Subgroup E := O ⊓ Q
  let O' : Subgroup E := O ⊓ N.comap θ
  have hsplit : ∀ o ∈ O', ∃ q ∈ M, q⁻¹ * o ∈ B := fun o ho => by
    obtain ⟨_, ha, ⟨q, hq, rfl⟩, hao⟩ := hNs _ ho.2
    exact ⟨q, ⟨hq, ha⟩, inv_mul_mem_comap.2 hao⟩
  have hO' : O' ≤ M ⊔ B := fun o ho => by
    obtain ⟨q, hq, hb⟩ := hsplit o ho
    simpa using mul_mem (mem_sup_left hq) (mem_sup_right hb)
  have hO'o : IsOpen (O' : Set E) := hO.inter (hN.preimage hE.cont)
  have D : Decomp l θ.ker B Q M P :=
    { le_C := ker_le_comap _, le_B := hBP, le_Q := hQP, le_M := inf_le_right
      norm_B := fun x hx b hb => conj_comap hS.norm_out hx hb
      norm_M := fun x hx q hq => ⟨hOn x (hPK hx) q hq.1, conj_comap hS.norm_in hx hq.2⟩
      decomp := fun x hx => by
        obtain ⟨a, ha, hao⟩ := hS.decomp _ hx
        obtain ⟨q, rfl⟩ := hE.surj a
        exact ⟨q, ha, q⁻¹ * x, inv_mul_mem_comap.2 hao, mul_inv_cancel_left _ _⟩
      comm_mem := fun q hq b hb => by
        rw [MonoidHom.mem_ker]
        have := comm_eq_one (hS.comm _ hq _ hb)
        simpa [Ham.Abelian2.comm] using this
      finite := mt (relIndex_eq_zero_of_le_left hO')
        (mt (relIndex_eq_zero_of_le_right hPK) (relIndex_ne_zero_of_isOpen hE.compact hO'o))
      coprime := fun q hq => by
        obtain ⟨n, hn, hnN⟩ := hS.coprime N hN _ hq
        obtain ⟨a, ha, ⟨o, ho, rfl⟩, hao⟩ := hNs _ hnN
        refine ⟨n, hn, ?_⟩
        have hb : o⁻¹ * q ^ n ∈ B := inv_mul_mem_comap.2 (by rwa [map_pow])
        simpa using mul_mem (mem_sup_left (show o ∈ M from ⟨ho, ha⟩)) (mem_sup_right hb) }
  have hφO : ∀ i, ∀ o ∈ O, o ∈ B → φ i o = 0 := fun i o ho hb =>
    hUφ i o (mem_iInf.1 (hOU ho).2 i) hb
  choose F hF hFB hFM using fun i =>
    D.exists_extend (hφ i).1 (hφ i).2.2 fun o ho => hφO i o ho.1
  refine wide_of_extend (O := O') ι (fun t ht => ht) (ker_le_comap _)
    (inf_le_left.trans hOP) (fun c hc => ?_) (fun x hx => conj_comap hS.norm (hE.mem s) hx)
    (fun x hx => ⟨hOn _ (hE.mem s) x hx.1, conj_comap hNn (hE.mem s) hx.2⟩) hF
    (fun i o ho => ?_) fun v => ?_
  · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_near hO'o (hE.dense c hc)
    refine ⟨t, ?_, ht⟩
    have := mul_mem (ker_le_comap V hc) (hOP ht.1)
    rwa [mul_inv_cancel_left] at this
  · obtain ⟨q, hq, hb⟩ := hsplit o ho
    rw [← mul_inv_cancel_left q o, hF i q (hOP hq.1) _ (hBP hb), hFM i q hq, hFB i _ hb,
      hφO i _ (mul_mem (inv_mem hq.1) ho.1) hb, add_zero]
  · obtain ⟨c, hc, hv⟩ := hon v
    refine ⟨c, hc, fun i => ?_⟩
    have hsc : ι s * c * (ι s)⁻¹ ∈ θ.ker := θ.normal_ker.conj_mem c hc _
    change F i _ - F i c = _
    rw [hFB i _ (ker_le_comap _ hsc), hFB i _ (ker_le_comap _ hc)]
    exact hv i

/-- A window at scale `X`. -/
def HasWindow {L : Type} (θ : E →* A) (ι : Γ →* E) (K : Subgroup A) (l : ℕ)
    (size : L → ℝ) (good : L → Set Γ) (C₁ C₈ X : ℝ) : Prop :=
  ∃ (lev : L) (V Vin Vout : Subgroup A), Split l K V Vin Vout ∧ size lev ≤ X ^ C₁ ∧
    (((V.comap θ).comap ι).index : ℝ) ≤ X ^ C₈ ∧
    ∀ t ∈ good lev, θ (ι t) ∈ V ∧ ∃ s, Commute s t ∧ WideKer θ l V Vout (width X) (ι s)

/-- **Proposition 21, abstract form.** Windows do not exist at large scales. -/
theorem Ext.no_window {L : Type} (hE : Ext θ ι K) {size : L → ℝ} {good : L → Set Γ}
    (hcrit : CriterionFor size good) (hl : l.Prime) {C₁ C₈ : ℝ} (h₁ : 1 ≤ C₁)
    (h₈ : 1 ≤ C₈) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ¬ HasWindow θ ι K l size good C₁ C₈ X := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨X₀, hX₀⟩ := no_caught hcrit hl h₁ h₈
  refine ⟨X₀, ?_⟩
  rintro X hX ⟨lev, V, Vin, Vout, hS, hlev, hidx, hgood⟩
  refine hX₀ X hX lev _ (hE.normal hS) (hE.finiteIndex hS) hlev hidx fun t ht => ?_
  obtain ⟨htV, s, hc, hw⟩ := hgood t ht
  exact ⟨htV, s, hE.wide hS hw, hc⟩

end Ext

end QuaternionKernel.Abelian2
