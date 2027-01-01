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

public import FunctionFieldKernel.Abelian.Exist

/-!
# Margulis' endgame
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false

namespace Margulis

noncomputable section

set_option linter.style.openClassical false

open Classical

/-- **Margulis' endgame** (Platonov–Rapinchuk, Lemmas 9.11 and 9.13 and the end of §9.2),
stated inside an ambient group `H`.

`F` and `N ≤ F` are normal in `H`, `F/N` is finite and `K` is central in `H`. Assume that
modulo `K N` the squares of elements of `H` are exactly the elements of `F`, that `F/N` has
no character of prime order, that every element of `F/N` is conjugate in `F/N` to its
inverse, and that for every normal subgroup `C` of finite index containing `K` and `N` and
every `x`, some coset `x N` meets an abelian subgroup `L` with `H = L F C`. Then `F ≤ N`. -/
def MargulisCrit : Prop :=
  ∀ (H : Type) [Group H] (F N K : Subgroup H),
    F.Normal → N.Normal → N ≤ F → N.relIndex F ≠ 0 → K ≤ Subgroup.center H →
    (∀ x : H, ∃ f ∈ F, ∃ s ∈ K, x * x = f * s) →
    (∀ f ∈ F, ∃ (x : H), ∃ s ∈ K, ∃ n ∈ N, f = x * x * s * n) →
    (∀ q : ℕ, q.Prime → ∀ φ : H → ZMod q,
      (∀ g ∈ F, ∀ h ∈ F, φ (g * h) = φ g + φ h) → (∀ n ∈ N, φ n = 0) → ∀ g ∈ F, φ g = 0) →
    (∀ f ∈ F, ∃ g ∈ F, g * f * g⁻¹ * f ∈ N) →
    (∀ C : Subgroup H, C.Normal → C.FiniteIndex → K ≤ C → N ≤ C →
      ∀ x : H, ∃ L : Subgroup H, (∀ a ∈ L, ∀ b ∈ L, a * b = b * a) ∧
        (∃ n ∈ N, x * n ∈ L) ∧ ∀ h : H, ∃ l ∈ L, ∃ f ∈ F, ∃ c ∈ C, h = l * f * c) →
    F ≤ N

/-- If `F/M` is finite and abelian and has no character of prime order, it is trivial. -/
theorem le_of_no_char {G : Type} [Group G] {F M : Subgroup G} (hfin : M.relIndex F ≠ 0)
    (hab : ∀ a ∈ F, ∀ b ∈ F, a * b * a⁻¹ * b⁻¹ ∈ M)
    (hχ : ∀ q : ℕ, q.Prime → ∀ φ : G → ZMod q,
      (∀ g ∈ F, ∀ h ∈ F, φ (g * h) = φ g + φ h) → (∀ n ∈ M, n ∈ F → φ n = 0) →
      ∀ g ∈ F, φ g = 0) : F ≤ M := by
  intro g hg
  by_contra hgM
  let M' := M.subgroupOf F
  have : M'.Normal := ⟨fun m hm f => by
    have h1 : f * m * f⁻¹ * m⁻¹ ∈ M' := hab f f.2 m m.2
    simpa using M'.mul_mem h1 hm⟩
  have : Finite (F ⧸ M') := Subgroup.index_ne_zero_iff_finite.mp hfin
  let _ : CommGroup (F ⧸ M') :=
    { (inferInstance : Group (F ⧸ M')) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have h1 : b⁻¹ * a⁻¹ * b⁻¹⁻¹ * a⁻¹⁻¹ ∈ M' := hab _ (b⁻¹).2 _ (a⁻¹).2
        simpa [mul_assoc] using h1 }
  have hne : ((⟨g, hg⟩ : F) : F ⧸ M') ≠ 1 := fun h =>
    hgM (Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h))
  obtain ⟨q, hq, ψ, x, hx⟩ := AbelianLayer.exists_char_of_finite hne
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective x
  let Y : F →* Multiplicative (ZMod q) := ψ.comp (QuotientGroup.mk' M')
  let φ : G → ZMod q := fun x => if h : x ∈ F then Multiplicative.toAdd (Y ⟨x, h⟩) else 0
  have hφ : ∀ x : F, φ x = Multiplicative.toAdd (Y x) := fun x => dite_eq_left x.2
  have h0 := hχ q hq φ (fun a ha b hb => by
      rw [hφ ⟨a, ha⟩, hφ ⟨b, hb⟩, hφ ⟨a * b, mul_mem ha hb⟩]
      exact congrArg Multiplicative.toAdd (map_mul Y ⟨a, ha⟩ ⟨b, hb⟩))
    (fun n hn hnF => by
      rw [hφ ⟨n, hnF⟩]
      have : Y ⟨n, hnF⟩ = 1 := by
        change ψ ((⟨n, hnF⟩ : F) : F ⧸ M') = 1
        rw [(QuotientGroup.eq_one_iff (N := M') _).mpr hn, map_one]
      rw [this, toAdd_one]) d d.2
  rw [hφ d] at h0
  exact hx h0

/-- A maximal normal subgroup between `N` and `F`. -/
theorem exists_max_normal {G : Type} [Group G] {F N : Subgroup G} [N.Normal] (hNF : N ≤ F)
    (hfin : N.relIndex F ≠ 0) (hlt : ¬ F ≤ N) :
    ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ M ≤ F ∧ ¬ F ≤ M ∧
      ∀ A : Subgroup G, A.Normal → M ≤ A → A ≤ F → A ≤ M ∨ F ≤ A := by
  let P : ℕ → Prop := fun i => ∃ M : Subgroup G, M.Normal ∧ N ≤ M ∧ M ≤ F ∧ ¬ F ≤ M ∧
    M.relIndex F = i
  have hP : ∃ i, P i := ⟨_, N, inferInstance, le_rfl, hNF, hlt, rfl⟩
  obtain ⟨M, hM, hNM, hMF, hFM, hi⟩ := Nat.find_spec hP
  refine ⟨M, hM, hNM, hMF, hFM, fun A hA hMA hAF => ?_⟩
  by_cases hFA : F ≤ A
  · exact Or.inr hFA
  left
  have h1 := Nat.find_min' hP ⟨A, hA, hNM.trans hMA, hAF, hFA, rfl⟩
  have h2 := Subgroup.relIndex_mul_relIndex M A F hMA hAF
  have h3 := Subgroup.relIndex_mul_relIndex N M F hNM hMF
  rw [← hi] at h1
  rw [← Subgroup.relIndex_eq_one]
  have h4 : M.relIndex F ≠ 0 := fun h => hfin (by rw [← h3, h, mul_zero])
  have h5 : 0 < A.relIndex F := Nat.pos_of_ne_zero fun h => h4 (by rw [← h2, h, mul_zero])
  have h6 : 0 < M.relIndex A := Nat.pos_of_ne_zero fun h => h4 (by rw [← h2, h, zero_mul])
  by_contra h7
  have h8 : 2 ≤ M.relIndex A := by omega
  nlinarith

section Endgame

variable {Δ : Type} [Group Δ] [Finite Δ] (Γ : Subgroup Δ) [Γ.Normal]

/-- An abelian supplement of `Γ` has at least `|Δ/Γ|` elements of order dividing two. -/
theorem index_le_card_two (hsq : ∀ d : Δ, d * d ∈ Γ) (B : Subgroup Δ)
    (hB : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hsup : B ⊔ Γ = ⊤) :
    Γ.index ≤ Nat.card {b : B // (b : Δ) * b = 1} := by
  let _ : CommGroup B :=
    { (inferInstance : Group B) with mul_comm := fun a b => Subtype.ext (hB a a.2 b b.2) }
  let s : B →* B := powMonoidHom 2
  have hs : ∀ b : B, ((s b : B) : Δ) = b * b := fun b => by simp [s, pow_two]
  have hle : s.range ≤ Γ.subgroupOf B := by
    rintro _ ⟨b, rfl⟩
    rw [Subgroup.mem_subgroupOf, hs]
    exact hsq b
  have h1 : (Γ.subgroupOf B).index = Γ.index := by
    change Γ.relIndex B = _
    rw [← Subgroup.relIndex_sup_right B Γ, hsup, Subgroup.relIndex_top_right]
  have h2 : s.range.index = Nat.card s.ker := by
    have a1 := s.ker.card_mul_index
    have a2 := s.range.index_mul_card
    rw [Subgroup.index_ker] at a1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (a2.trans a1.symm)
  have h3 : (Γ.subgroupOf B).index ≤ s.range.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le hle)
  rw [← h1]
  refine (h3.trans h2.le).trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun b => ?_)))
  rw [MonoidHom.mem_ker, ← hs, OneMemClass.coe_eq_one]

/-- The endgame in the finite quotient `Δ`. -/
theorem eq_bot_of_squares (hsq : ∀ d : Δ, d * d ∈ Γ) (hsurj : ∀ g ∈ Γ, ∃ d : Δ, d * d = g)
    (hab : ∀ A : Subgroup Δ, A.Normal → A ≤ Γ → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      ∀ a ∈ A, a = 1)
    (hinv : ∀ g ∈ Γ, ∃ h ∈ Γ, h * g * h⁻¹ = g⁻¹)
    (hsupp : ∀ d : Δ, ∃ B : Subgroup Δ, (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ d ∈ B ∧
      B ⊔ Γ = ⊤) : ∀ g ∈ Γ, g = 1 := by
  -- Every fiber of squaring has at least `|Δ/Γ|` elements.
  have hfib : ∀ g : Γ, ∃ e : Fin Γ.index → Δ, Function.Injective e ∧ ∀ i, e i * e i = g := by
    intro g
    obtain ⟨d, hd⟩ := hsurj g g.2
    obtain ⟨B, hB, hdB, hsup⟩ := hsupp d
    have hc := index_le_card_two Γ hsq B hB hsup
    obtain ⟨e⟩ : Nonempty (Fin Γ.index ↪ {b : B // (b : Δ) * b = 1}) := by
      have := Fintype.ofFinite {b : B // (b : Δ) * b = 1}
      exact Function.Embedding.nonempty_of_card_le (by simpa using hc)
    refine ⟨fun i => d * (e i : B), fun i j h => e.injective (Subtype.ext (Subtype.ext
      (mul_left_cancel h))), fun i => ?_⟩
    have h1 : d * ((e i : B) : Δ) = (e i : B) * d := hB d hdB _ (e i : B).2
    calc d * (e i : B) * (d * (e i : B)) = d * ((e i : B) * d) * (e i : B) := by
          simp only [mul_assoc]
      _ = d * d * ((e i : B) * (e i : B)) := by rw [← h1]; simp only [mul_assoc]
      _ = g := by rw [hd, (e i).2, mul_one]
  choose e he hes using hfib
  -- Hence every fiber has exactly that many.
  let E : Γ × Fin Γ.index → Δ := fun p => e p.1 p.2
  have hE : Function.Bijective E := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_, by rw [Nat.card_prod, Nat.card_fin, Γ.card_mul_index]⟩
    rintro ⟨g, i⟩ ⟨g', j⟩ h
    have h' : e g i = e g' j := h
    have hg : g = g' := Subtype.ext (by rw [← hes g i, ← hes g' j, h'])
    subst hg
    rw [he g h']
  have hcard : Nat.card {d : Δ // d * d = 1} ≤ Γ.index := by
    have : Function.Surjective fun i : Fin Γ.index => (⟨e 1 i, hes 1 i⟩ : {d : Δ // d * d = 1}) := by
      rintro ⟨d, hd⟩
      obtain ⟨⟨g, i⟩, rfl⟩ := hE.2 d
      have hg : g = 1 := Subtype.ext ((hes g i).symm.trans hd)
      subst hg
      exact ⟨i, rfl⟩
    simpa using Nat.card_le_card_of_surjective _ this
  -- So all involutions lie in one abelian group.
  obtain ⟨B, hB, -, hsup⟩ := hsupp 1
  have hmem : ∀ d : Δ, d * d = 1 → d ∈ B := by
    let j : {b : B // (b : Δ) * b = 1} → {d : Δ // d * d = 1} := fun b => ⟨b.1, b.2⟩
    have hj : Function.Bijective j := by
      rw [Nat.bijective_iff_injective_and_card]
      have hinj : Function.Injective j := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : {d : Δ // d * d = 1} => x.1) h))
      exact ⟨hinj, le_antisymm (Nat.card_le_card_of_injective j hinj)
        (hcard.trans (index_le_card_two Γ hsq B hB hsup))⟩
    intro d hd
    obtain ⟨b, hb⟩ := hj.2 ⟨d, hd⟩
    have : ((b : B) : Δ) = d := congrArg Subtype.val hb
    exact this ▸ (b : B).2
  let A : Subgroup Δ :=
    { carrier := {a | a ∈ Γ ∧ a * a = 1}
      one_mem' := ⟨Γ.one_mem, mul_one 1⟩
      mul_mem' := fun {a b} ha hb => ⟨Γ.mul_mem ha.1 hb.1, by
        have h1 := hB a (hmem a ha.2) b (hmem b hb.2)
        calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
          _ = a * a * (b * b) := by rw [← h1]; simp only [mul_assoc]
          _ = 1 := by rw [ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, by rw [← mul_inv_rev, ha.2, inv_one]⟩ }
  have hA : A.Normal := ⟨fun a ha d => ⟨Subgroup.Normal.conj_mem a ha.1 d, by
    calc d * a * d⁻¹ * (d * a * d⁻¹) = d * (a * a) * d⁻¹ := by group
      _ = 1 := by rw [ha.2]; group⟩⟩
  have htwo : ∀ a ∈ Γ, a * a = 1 → a = 1 := fun a ha h =>
    hab A hA (fun _ h => h.1) (fun a ha b hb => hB a (hmem a ha.2) b (hmem b hb.2)) a ⟨ha, h⟩
  intro g hg
  obtain ⟨h, hh, hinv⟩ := hinv g hg
  have hcomm : Commute (h * h) g := by
    have : h * h * g * (h * h)⁻¹ = g := by
      calc h * h * g * (h * h)⁻¹ = h * (h * g * h⁻¹) * h⁻¹ := by group
        _ = (h * g * h⁻¹)⁻¹ := by rw [conj_inv, hinv]
        _ = g := by rw [hinv, inv_inv]
    exact mul_inv_eq_iff_eq_mul.mp this
  have hpos := orderOf_pos h
  have hpow := pow_orderOf_eq_one h
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (orderOf h)
  · rw [hj, two_mul, pow_add] at hpow
    exact absurd (htwo _ (Γ.pow_mem hh j) hpow) (pow_ne_one_of_lt_orderOf (by omega) (by omega))
  · rw [hj, pow_succ, pow_mul, pow_two] at hpow
    have hc : Commute h g := by
      have h1 : Commute ((h * h) ^ j * h) g := by rw [hpow]; exact Commute.one_left g
      have h2 := ((hcomm.pow_left j).inv_left).mul_left h1
      rwa [inv_mul_cancel_left] at h2
    rw [hc.eq, mul_inv_cancel_right] at hinv
    exact htwo g hg (by nth_rw 2 [hinv]; exact mul_inv_cancel g)

end Endgame

section Action

variable {H : Type} [Group H] (F M : Subgroup H) [F.Normal] [M.Normal]

/-- Conjugation by `x` on `F/M`. -/
def conjOn (x : H) : F ⧸ M.subgroupOf F → F ⧸ M.subgroupOf F :=
  Quotient.map' (MulAut.conjNormal x) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact Subgroup.Normal.conj_mem (H := M) _ h x

/-- The conjugation action of `H` on `F/M`. -/
def actOn : H →* Equiv.Perm (F ⧸ M.subgroupOf F) where
  toFun x :=
    { toFun := conjOn F M x
      invFun := conjOn F M x⁻¹
      left_inv := fun q => by
        induction q using QuotientGroup.induction_on with | H a => ?_
        exact congrArg _ (Subtype.ext (by simp))
      right_inv := fun q => by
        induction q using QuotientGroup.induction_on with | H a => ?_
        exact congrArg _ (Subtype.ext (by simp)) }
  map_one' := by
    ext q
    induction q using QuotientGroup.induction_on with | H a => ?_
    exact congrArg _ (Subtype.ext (by simp))
  map_mul' x y := by
    ext q
    induction q using QuotientGroup.induction_on with | H a => ?_
    exact congrArg _ (Subtype.ext (by simp))

theorem actOn_eq_one (x : H) : actOn F M x = 1 ↔ ∀ f ∈ F, x * f * x⁻¹ * f⁻¹ ∈ M := by
  have key : ∀ f : F, actOn F M x f = f ↔ x * f * x⁻¹ * (f : H)⁻¹ ∈ M := fun f => by
    change ((MulAut.conjNormal x f : F) : F ⧸ M.subgroupOf F) = f ↔ _
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    change (x * f * x⁻¹)⁻¹ * f ∈ M ↔ _
    constructor
    · intro h
      have h1 := M.inv_mem (Subgroup.Normal.conj_mem _ h (x * f * x⁻¹))
      convert h1 using 1
      group
    · intro h
      have h1 := M.inv_mem (Subgroup.Normal.conj_mem _ h (f : H)⁻¹)
      convert h1 using 1
      group
  constructor
  · intro h f hf
    exact (key ⟨f, hf⟩).mp (by rw [h]; rfl)
  · intro h
    ext q
    induction q using QuotientGroup.induction_on with | H a => ?_
    exact (key a).mpr (h a a.2)

end Action

/-- The reduction to the endgame, for an abstract finite quotient `π : H → Δ`. -/
theorem le_of_quot {H Δ : Type} [Group H] [Group Δ] [Finite Δ] {F N K M : Subgroup H}
    [F.Normal] [M.Normal] (π : H →* Δ) (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 1 ↔ ∀ f ∈ F, x * f * x⁻¹ * f⁻¹ ∈ M)
    (hNM : N ≤ M) (hMF : M ≤ F) (hK : K ≤ Subgroup.center H)
    (hab : ∀ A : Subgroup H, A.Normal → M ≤ A → A ≤ F →
      (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ M) → A ≤ M)
    (hsq : ∀ x : H, ∃ f ∈ F, ∃ s ∈ K, x * x = f * s)
    (hsurj : ∀ f ∈ F, ∃ (x : H), ∃ s ∈ K, ∃ n ∈ N, f = x * x * s * n)
    (hinv : ∀ f ∈ F, ∃ g ∈ F, g * f * g⁻¹ * f ∈ N)
    (hsupp : ∀ C : Subgroup H, C.Normal → C.FiniteIndex → K ≤ C → N ≤ C →
      ∀ x : H, ∃ L : Subgroup H, (∀ a ∈ L, ∀ b ∈ L, a * b = b * a) ∧
        (∃ n ∈ N, x * n ∈ L) ∧ ∀ h : H, ∃ l ∈ L, ∃ f ∈ F, ∃ c ∈ C, h = l * f * c) :
    F ≤ M := by
  have hM1 : ∀ m ∈ M, π m = 1 := fun m hm => (hker m).mpr fun f _ => by
    have := M.mul_mem hm (Subgroup.Normal.conj_mem _ (M.inv_mem hm) f)
    simpa only [mul_assoc] using this
  have hK1 : ∀ s ∈ K, π s = 1 := fun s hs => (hker s).mpr fun f _ => by
    rw [← Subgroup.mem_center_iff.mp (hK hs) f]
    simp
  have hCF : ∀ a ∈ F, π a = 1 → a ∈ M := fun a ha h =>
    hab (π.ker ⊓ F) inferInstance (fun m hm => ⟨hM1 m hm, hMF hm⟩) inf_le_right
      (fun a ha b hb => (hker a).mp ha.1 b hb.2) ⟨h, ha⟩
  have hcomm : ∀ a ∈ F, ∀ b ∈ F, π a * π b = π b * π a → a * b * a⁻¹ * b⁻¹ ∈ M :=
    fun a ha b hb h => hCF _ (F.mul_mem (Subgroup.Normal.conj_mem b hb a) (F.inv_mem hb)) (by
      simp only [map_mul, map_inv, h]; group)
  have : Finite (H ⧸ π.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toEquiv
  have : π.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (F.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  intro f hf
  refine hCF f hf (eq_bot_of_squares (F.map π) ?_ ?_ ?_ ?_ ?_ _ ⟨f, hf, rfl⟩)
  · intro d
    obtain ⟨x, rfl⟩ := hπ d
    obtain ⟨g, hg, s, hs, h⟩ := hsq x
    exact ⟨g, hg, by rw [← map_mul, h, map_mul, hK1 s hs, mul_one]⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨x, s, hs, n, hn, h⟩ := hsurj g hg
    exact ⟨π x, by rw [h]; simp [hK1 s hs, hM1 n (hNM hn)]⟩
  · rintro A hA hAle hAab _ ha
    obtain ⟨g, hg, rfl⟩ := hAle ha
    refine hM1 g (hab (A.comap π ⊓ F) inferInstance (fun m hm => ⟨?_, hMF hm⟩) inf_le_right
      (fun a ha b hb => hcomm a ha.2 b hb.2 (hAab _ ha.1 _ hb.1)) ⟨ha, hg⟩)
    change π m ∈ A
    rw [hM1 m hm]
    exact A.one_mem
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hgh⟩ := hinv g hg
    refine ⟨π h, ⟨h, hh, rfl⟩, eq_inv_of_mul_eq_one_left ?_⟩
    simpa using hM1 _ (hNM hgh)
  · intro d
    obtain ⟨x, rfl⟩ := hπ d
    obtain ⟨L, hL, ⟨n, hn, hxn⟩, hdec⟩ := hsupp π.ker inferInstance inferInstance hK1
      (fun n hn => hM1 n (hNM hn)) x
    refine ⟨L.map π, ?_, ⟨x * n, hxn, by rw [map_mul, hM1 n (hNM hn), mul_one]⟩,
      eq_top_iff.mpr fun d _ => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, hL a ha b hb]
    · obtain ⟨y, rfl⟩ := hπ d
      obtain ⟨l, hl, g, hg, c, hc, rfl⟩ := hdec y
      rw [map_mul, map_mul, (MonoidHom.mem_ker).mp hc, mul_one]
      exact Subgroup.mul_mem_sup ⟨l, hl, rfl⟩ ⟨g, hg, rfl⟩

/-- **Margulis' criterion.** -/
theorem margulis : MargulisCrit := by
  intro H _ F N K _ _ hNF hfin hK hsq hsurj hχ hinv hsupp
  by_contra hlt
  obtain ⟨M, _, hNM, hMF, hFM, hmax⟩ := exists_max_normal hNF hfin hlt
  have hfinM : M.relIndex F ≠ 0 := fun h => hfin (by
    rw [← Subgroup.relIndex_mul_relIndex N M F hNM hMF, h, mul_zero])
  have : Finite (F ⧸ M.subgroupOf F) := Subgroup.index_ne_zero_iff_finite.mp hfinM
  refine hFM (le_of_quot (actOn F M).rangeRestrict (actOn F M).rangeRestrict_surjective
    (fun x => by rw [← actOn_eq_one F M]; exact Subtype.ext_iff) hNM hMF hK ?_ hsq hsurj hinv
    hsupp)
  intro A hA hMA hAF hAab
  exact (hmax A hA hMA hAF).resolve_right fun hFA => hFM (le_of_no_char hfinM
    (fun a ha b hb => hAab a (hFA ha) b (hFA hb))
    fun q hq φ h1 h2 => hχ q hq φ h1 fun n hn => h2 n (hNM hn) (hNF hn))

end

end Margulis
