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

public import SuperApproximation.Return.Local
public import SuperApproximation.Return.Assembly

/-!
# The global return trip

From local coordinates at every prime we build the data of `RetPart'`: the tower of the
radical modulo `r` inside the Levi kernel modulo `thick κ r`, a set of powers of elements
of the cover filling the top layer, and the bound on the index.
-/

@[expose] public section

set_option linter.all false

namespace ProductTheory.Ret.Loc

open Finset Matrix
open Shared (QMat QVec DvdS DvdV moduli AffModel AffLink radOf KFam CoversIn ball mem_ball
  ball_le mul_mem_ball one_mem_ball prime_of_mem_pf fact_pos ppow_dvd_self mem_moduli_of_dvd
  relIndex_ne_zero' pow_mem_moduli)

noncomputable section

/-! ### Generic helpers -/

section Gen
variable {Γ : Type} [Group Γ]

theorem pow_mem_ball' {A : Set Γ} {g : Γ} (hg : g ∈ A) (n : ℕ) : g ^ n ∈ ball A n := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_ball
  | succ n ih => rw [pow_succ]; exact mul_mem_ball ih (mem_ball hg le_rfl)

theorem pow_fact_mem' {A K : Subgroup Γ} [A.Normal] [A.FiniteIndex] {B : ℕ}
    (hB : A.relIndex K ≤ B) {g : Γ} (hg : g ∈ K) : g ^ B.factorial ∈ A := by
  have h1 := Subgroup.pow_index_mem (A.subgroupOf K) ⟨g, hg⟩
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero relIndex_ne_zero') hB
  rw [hk, pow_mul]
  exact pow_mem (Subgroup.mem_subgroupOf.1 h1) k

theorem pow_mem_of_dvd {A : Subgroup Γ} {g : Γ} {m n : ℕ} (h : g ^ m ∈ A) (hd : m ∣ n) :
    g ^ n ∈ A := by
  obtain ⟨k, rfl⟩ := hd; rw [pow_mul]; exact pow_mem h k

/-- A bound on a relative index by counting labels. -/
theorem relIndex_le_card {A U : Subgroup Γ} {X : Type} [Finite X] (f : Γ → X)
    (h : ∀ g ∈ U, ∀ h ∈ U, f g = f h → g⁻¹ * h ∈ A) : A.relIndex U ≤ Nat.card X := by
  refine Nat.card_le_card_of_injective
    (fun x : U ⧸ A.subgroupOf U => f ((x.out : U) : Γ)) fun x y e => ?_
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  exact h _ (x.out).2 _ (y.out).2 e

theorem relIndex_le_index' {A U : Subgroup Γ} [A.FiniteIndex] : A.relIndex U ≤ A.index := by
  rw [← Subgroup.relIndex_top_right A]
  exact Subgroup.relIndex_le_of_le_right le_top relIndex_ne_zero'

/-- The intersection of finitely many subgroups. -/
def meet (S : Finset ℕ) (P : ℕ → Subgroup Γ) : Subgroup Γ := ⨅ p ∈ S, P p

theorem mem_meet {S : Finset ℕ} {P : ℕ → Subgroup Γ} {g : Γ} :
    g ∈ meet S P ↔ ∀ p ∈ S, g ∈ P p := by simp [meet]

theorem relIndex_meet_le (S : Finset ℕ) (P : ℕ → Subgroup Γ) (H : Subgroup Γ) (B : ℕ)
    (hf : ∀ p ∈ S, (P p).FiniteIndex) (hB : ∀ p ∈ S, (P p).relIndex H ≤ B) :
    (meet S P).FiniteIndex ∧ (meet S P).relIndex H ≤ B ^ #S := by
  induction S using Finset.induction_on with
  | empty => simp [meet]; infer_instance
  | insert p S hp ih =>
    obtain ⟨i1, i2⟩ := ih (fun q hq => hf q (mem_insert_of_mem hq))
      (fun q hq => hB q (mem_insert_of_mem hq))
    have := hf p (mem_insert_self p S)
    rw [meet, Finset.iInf_insert, card_insert_of_notMem hp, pow_succ']
    exact ⟨inferInstanceAs (P p ⊓ meet S P).FiniteIndex,
      Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul (hB p (mem_insert_self p S)) i2)⟩

end Gen

/-! ### Congruences modulo a composite number -/

section Comp
variable {q₀ d n q : ℕ}

theorem dvdS_of_ppow (hq : 0 < q) {x : ℚ} (hx : x ∈ Expansion.sint q₀)
    (h : ∀ p ∈ q.primeFactors, DvdS q₀ (p ^ q.factorization p) x) : DvdS q₀ q x := by
  have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  rw [← Nat.prod_factorization_pow_eq_self hq.ne']
  exact Expansion.dvdS_prod _ _ (fun p hp => pow_pos (hpr p hp).pos _)
    (fun p hp r hr hne => Nat.Coprime.pow _ _ ((Nat.coprime_primes (hpr p hp) (hpr r hr)).2 hne))
    hx h

theorem inM_mL_of_ppow (hq : 0 < q) {x : QMat d} (hx : x ∈ mL q₀ d)
    (h : ∀ p ∈ q.primeFactors, InM (mL q₀ d) (p ^ q.factorization p) x) : InM (mL q₀ d) q x :=
  inM_mL.2 fun i j => dvdS_of_ppow hq (hx i j) fun p hp => inM_mL.1 (h p hp) i j

theorem inM_vL_of_ppow (hq : 0 < q) {x : QVec n} (hx : x ∈ vL q₀ n)
    (h : ∀ p ∈ q.primeFactors, InM (vL q₀ n) (p ^ q.factorization p) x) : InM (vL q₀ n) q x :=
  inM_vL.2 fun i => dvdS_of_ppow hq (hx i) fun p hp => inM_vL.1 (h p hp) i

theorem inM_trans {V : Type*} [AddCommGroup V] {L : AddSubgroup V} {m : ℕ} {x y z : V}
    (h : InM L m (x - y)) (h' : InM L m (y - z)) : InM L m (x - z) := by
  simpa using h.add h'

theorem inM_symm {V : Type*} [AddCommGroup V] {L : AddSubgroup V} {m : ℕ} {x y : V}
    (h : InM L m (x - y)) : InM L m (y - x) := by simpa using h.neg

theorem inM_mv_l {m : ℕ} {A : QMat n} {x : QVec n} (hA : InM (mL q₀ n) m A) (hx : x ∈ vL q₀ n) :
    InM (vL q₀ n) m (A *ᵥ x) := by
  obtain ⟨y, hy, rfl⟩ := hA
  exact ⟨y *ᵥ x, fun i => sum_mem fun j _ => mul_mem (hy i j) (hx j), smul_mulVec _ _ _⟩

theorem inM_mv_r {m : ℕ} {A : QMat n} {x : QVec n} (hA : A ∈ mL q₀ n) (hx : InM (vL q₀ n) m x) :
    InM (vL q₀ n) m (A *ᵥ x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨A *ᵥ y, fun i => sum_mem fun j _ => mul_mem (hA i j) (hy j), mulVec_smul _ _ _⟩

end Comp

/-! ### Vectors of elements of the Levi kernel -/

variable {q₀ d r N : ℕ} {Ω : Finset (GL (Fin d) ℚ)} {M : AffModel q₀ d Ω}

section Vec
variable {q : ℕ} {g h : SuperApproximation.gen Ω}

theorem v_mem (g : SuperApproximation.gen Ω) : M.v g ∈ vL q₀ M.n := M.v_int g

theorem inM_S (hq : q ∈ moduli q₀) (hg : g ∈ M.kH q) : InM (mL q₀ M.n) q (M.S g - 1) := by
  rw [Shared.AffModel.kH_eq hq] at hg
  exact (inM_gm_iff M.sS g).2 ((Shared.AffModel.redFam_rker _ q hq g).1 hg.2)

theorem v_mul_cong (hq : q ∈ moduli q₀) (hg : g ∈ M.kH q) (h : SuperApproximation.gen Ω) :
    InM (vL q₀ M.n) q (M.v (g * h) - (M.v g + M.v h)) := by
  have := inM_mv_l (inM_S hq hg) (v_mem (M := M) h)
  rwa [sub_mulVec, one_mulVec, ← add_sub_add_left_eq_sub, ← M.v_mul'] at this

theorem v_pow_cong (hq : q ∈ moduli q₀) (hg : g ∈ M.kH q) (n : ℕ) :
    InM (vL q₀ M.n) q (M.v (g ^ n) - n • M.v g) := by
  induction n with
  | zero => simpa [M.v_one] using InM.zero
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact inM_trans (v_mul_cong hq (pow_mem hg n) g) (by simpa using ih)

theorem v_cong_of_kA (hq : q ∈ moduli q₀) (hh : h ∈ M.kH q) (hk : g⁻¹ * h ∈ M.kA q) :
    g ∈ M.kH q ∧ InM (vL q₀ M.n) q (M.v g - M.v h) := by
  obtain ⟨k1, k2⟩ := (M.mem_kA q hq _).1 hk
  have hg : g ∈ M.kH q := by simpa using mul_mem hh (inv_mem k1)
  refine ⟨hg, ?_⟩
  have := (v_mul_cong hq hg (g⁻¹ * h)).add (inM_vL.2 k2)
  rw [mul_inv_cancel_left] at this
  refine inM_symm ?_
  convert this using 1; abel

end Vec

/-! ### Global coordinates -/

variable {L : AffLink M}

/-- `z` are coordinates of `g` modulo `q`. -/
def CoordAt (C : RCoord q₀ (radOf Ω L.π) N L.φ) (q : ℕ) (g : SuperApproximation.gen Ω)
    (z : Fin N → ℕ) : Prop :=
  InM (mL q₀ d) q (gm (rho M) g - ex C z) ∧ InM (vL q₀ M.n) q (L.φ (C.emb (zq z)) - M.v g)

/-- Local coordinates at all primes. -/
structure GSys (C : RCoord q₀ (radOf Ω L.π) N L.φ) where
  /-- The thickening. -/
  κ : ℕ
  /-- The fixed loss in the modulus of the coordinates. -/
  cs : ℕ
  cs_pos : 0 < cs
  /-- A fixed subgroup of finite index. -/
  Gs : Subgroup (SuperApproximation.gen Ω)
  Gs_fin : Gs.FiniteIndex
  Gs_nor : Gs.Normal
  /-- The subgroup at the prime `p`. -/
  P : ℕ → Subgroup (SuperApproximation.gen Ω)
  B : ℕ
  B_pos : 0 < B
  P_fin : ∀ p, p.Prime → ¬ p ∣ q₀ → (P p).FiniteIndex
  P_nor : ∀ p, p.Prime → ¬ p ∣ q₀ → (P p).Normal
  P_le : ∀ p, p.Prime → ¬ p ∣ q₀ → (P p).relIndex (M.ker p) ≤ B
  loc : ∀ p, p.Prime → ¬ p ∣ q₀ → ∀ m, 1 ≤ m → ∀ g ∈ Gs, g ∈ P p → g ∈ M.kH (p ^ (m + κ)) →
    ∃ z : Fin N → ℕ, ∀ z', Cong (p ^ (m + cs.factorization p)) z z' → CoordAt C (p ^ m) g z'

variable {C : RCoord q₀ (radOf Ω L.π) N L.φ}

theorem CoordAt.inv_mul {q : ℕ} {g h : SuperApproximation.gen Ω} {z : Fin N → ℕ}
    (hg : CoordAt C q g z) (hh : CoordAt C q h z) : Expansion.Dv q (rho M (g⁻¹ * h) - 1) := by
  rw [← inM_gm_iff, gm_mul, ← gm_inv_mul (rho M) g, ← mul_sub]
  exact (inM_trans hh.1 (inM_symm hg.1)).mul_l (gm_mem _ _)

namespace GSys
variable (T : GSys C)

/-- The exponent carrying the Levi kernel into `U`. -/
def b : ℕ := T.Gs.index * T.B.factorial

theorem b_pos : 0 < T.b :=
  have := T.Gs_fin
  Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) (Nat.factorial_pos _)

/-- The Levi kernel. -/
abbrev H (q : ℕ) : Subgroup (SuperApproximation.gen Ω) := M.kH (thick T.κ q)

/-- The elements of the Levi kernel having coordinates. -/
def U (q : ℕ) : Subgroup (SuperApproximation.gen Ω) := (T.Gs ⊓ meet q.primeFactors T.P) ⊓ T.H q

theorem U_le (q : ℕ) : T.U q ≤ T.H q := inf_le_right

theorem le_ker {q p : ℕ} (hq : q ∈ moduli q₀) (hp : p ∈ q.primeFactors) : T.H q ≤ M.ker p :=
  have hθ := thick_mem T.κ hq
  (M.famH.anti _ hθ _ ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_thick _ hq.1.ne'))).trans
    (Shared.AffModel.kH_le_ker (mem_moduli_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)))

theorem pow_mem_U {q : ℕ} (hq : q ∈ moduli q₀) {g : SuperApproximation.gen Ω} (hg : g ∈ T.H q) :
    g ^ T.b ∈ T.U q := by
  have := T.Gs_nor
  refine ⟨⟨pow_mem_of_dvd (Subgroup.pow_index_mem _ g) (dvd_mul_right _ _),
    mem_meet.2 fun p hp => ?_⟩, pow_mem hg _⟩
  obtain ⟨h1, h2⟩ := prime_of_mem_pf hq hp
  have := T.P_fin p h1 h2
  have := T.P_nor p h1 h2
  exact pow_mem_of_dvd (pow_fact_mem' (T.P_le p h1 h2) (T.le_ker hq hp hg)) (dvd_mul_left _ _)

theorem relIndex_U_le {q : ℕ} (hq : q ∈ moduli q₀) :
    (T.U q).FiniteIndex ∧ (T.U q).relIndex (T.H q) ≤ T.Gs.index * T.B ^ #q.primeFactors := by
  have := T.Gs_fin
  have := M.famH.fin _ (thick_mem T.κ hq)
  obtain ⟨i1, i2⟩ := relIndex_meet_le q.primeFactors T.P (T.H q) T.B
    (fun p hp => T.P_fin p (prime_of_mem_pf hq hp).1 (prime_of_mem_pf hq hp).2) fun p hp => by
      have := T.P_fin p (prime_of_mem_pf hq hp).1 (prime_of_mem_pf hq hp).2
      exact (Subgroup.relIndex_le_of_le_right (T.le_ker hq hp) relIndex_ne_zero').trans
        (T.P_le p (prime_of_mem_pf hq hp).1 (prime_of_mem_pf hq hp).2)
  refine ⟨inferInstanceAs ((T.Gs ⊓ meet q.primeFactors T.P) ⊓ T.H q).FiniteIndex, ?_⟩
  rw [U, Subgroup.inf_relIndex_right]
  exact Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul relIndex_le_index' i2)

/-- Global coordinates. -/
theorem coord {q : ℕ} (hq : q ∈ moduli q₀) {g : SuperApproximation.gen Ω} (hg : g ∈ T.U q) :
    ∃ z : Fin N → ℕ, ∀ z', Cong (q * T.cs) z z' → CoordAt C q g z' := by
  have hpr : ∀ p ∈ q.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have key : ∀ p ∈ q.primeFactors, ∃ z : Fin N → ℕ, ∀ z',
      Cong (p ^ (q.factorization p + T.cs.factorization p)) z z' → CoordAt C (p ^ q.factorization p) g z' := by
    intro p hp
    obtain ⟨h1, h2⟩ := prime_of_mem_pf hq hp
    refine T.loc p h1 h2 _ (fact_pos hp) g hg.1.1 (mem_meet.1 hg.1.2 p hp)
      (M.famH.anti _ (thick_mem T.κ hq) _ ?_ hg.2)
    exact dvd_prod_of_mem (fun p => p ^ (q.factorization p + T.κ)) hp
  choose! z hz using key
  set m : ℕ → ℕ := fun p => p ^ (q.factorization p + T.cs.factorization p)
  let w := fun i : Fin N => Nat.chineseRemainderOfFinset (fun p => z p i) m
    q.primeFactors (fun p hp => pow_ne_zero _ (hpr p hp).ne_zero)
    (fun p hp r hr hne => Nat.Coprime.pow _ _ ((Nat.coprime_primes (hpr p hp) (hpr r hr)).2 hne))
  refine ⟨fun i => (w i).1, fun z' hz' => ?_⟩
  have h3 : ∀ p ∈ q.primeFactors, CoordAt C (p ^ q.factorization p) g z' := fun p hp => by
    have hd : m p ∣ q * T.cs := by
      simp only [m, pow_add]; exact mul_dvd_mul ppow_dvd_self ppow_dvd_self
    exact hz p hp z' fun i => ((w i).2 p hp).symm.trans ((hz' i).of_dvd hd)
  exact ⟨inM_mL_of_ppow hq.1 (sub_mem (gm_mem _ _) (C.int_exp z')) fun p hp => (h3 p hp).1,
    inM_vL_of_ppow hq.1 (sub_mem (C.int_phi z') (v_mem g)) fun p hp => (h3 p hp).2⟩

/-- The constant in the size bound. -/
def c₁ : ℕ := T.Gs.index * T.cs ^ N

theorem size {q : ℕ} (hq : q ∈ moduli q₀) {K : Subgroup (SuperApproximation.gen Ω)} [K.FiniteIndex]
    (hK : ∀ g, Expansion.Dv q (rho M g - 1) → g ∈ K) :
    K.relIndex (T.H q) ≤ T.c₁ * T.B ^ #q.primeFactors * q ^ N := by
  obtain ⟨i1, i2⟩ := T.relIndex_U_le hq
  have : NeZero (q * T.cs) := ⟨(Nat.mul_pos hq.1 T.cs_pos).ne'⟩
  choose! z hz using fun g (hg : g ∈ T.U q) => T.coord hq hg
  have i3 : K.relIndex (T.U q) ≤ (q * T.cs) ^ N := by
    have := relIndex_le_card (A := K) (U := T.U q) (fun g i => (z g i : ZMod (q * T.cs)))
      fun g hg h hh e => hK _ ((hz g hg (z h) fun i =>
        (ZMod.natCast_eq_natCast_iff _ _ _).1 (congrFun e i)).inv_mul (hz h hh _ (Cong.refl _ _)))
    simpa using this
  have i4 : K.relIndex (T.H q) ≤ K.relIndex (T.U q) * (T.U q).relIndex (T.H q) := by
    have e : (K ⊓ T.U q).relIndex (T.H q) = K.relIndex (T.U q) * (T.U q).relIndex (T.H q) := by
      rw [← Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.2 (T.U_le q)]
    rw [← e]
    exact Subgroup.relIndex_le_of_le_left inf_le_left relIndex_ne_zero'
  calc _ ≤ (q * T.cs) ^ N * (T.Gs.index * T.B ^ #q.primeFactors) :=
        i4.trans (Nat.mul_le_mul i3 i2)
    _ = _ := by rw [c₁, mul_pow]; ring

/-- The powers of elements of `Y` that lie in `U`. -/
def X (q : ℕ) (Y : Set (SuperApproximation.gen Ω)) : Set (SuperApproximation.gen Ω) :=
  {x | x ∈ T.U q ∧ ∃ y ∈ Y, x = y ^ T.b}

/-- An integer vector over `ℚ`. -/
abbrev iq {n : ℕ} (w : Fin n → ℤ) : QVec n := fun i => w i

theorem fills {q e c₀ : ℕ} (hq : q ∈ moduli q₀) (he : e ∣ thick T.κ q)
    (hfill : ∀ w : Fin M.n → ℤ, ∃ g, M.IsVec (thick T.κ q) (fun i => (c₀ : ℚ) * w i) g)
    {Y : Set (SuperApproximation.gen Ω)} (hY : CoversIn (M.kA e) (M.kA (thick T.κ q)) Y)
    (w : Fin M.n → ℤ) : ∃ x ∈ T.X q Y, ∃ z, CoordAt C q x z ∧
      InM (vL q₀ M.n) q (L.φ (C.emb (zq z)) - (T.b * c₀ * e) • iq w) := by
  have hθ := thick_mem T.κ hq
  have hte := mem_moduli_of_dvd hθ he
  obtain ⟨g, hg, hv⟩ := hfill w
  have hv' : InM (vL q₀ M.n) (thick T.κ q) (M.v g - c₀ • iq w) := by
    convert inM_vL.2 hv 
  have h1 : InM (vL q₀ M.n) (thick T.κ q) (M.v (g ^ e) - e • c₀ • iq w) :=
    inM_trans (v_pow_cong hθ hg e) (by rw [← smul_sub]; exact hv'.nsmul e)
  have hge : g ^ e ∈ M.kA e := (M.mem_kA e hte _).2 ⟨M.famH.anti _ hθ _ he (pow_mem hg e),
    inM_vL.1 (by
      have h2 : InM (vL q₀ M.n) e (e • c₀ • iq w) := ⟨_, (vL q₀ M.n).nsmul_mem (int_vL w) c₀, rfl⟩
      simpa using (h1.of_dvd he).add h2)⟩
  obtain ⟨y, hy, hyg⟩ := hY _ hge
  obtain ⟨hy1, hy2⟩ := v_cong_of_kA hθ (pow_mem hg e) hyg
  have hx := T.pow_mem_U hq hy1
  obtain ⟨z, hz⟩ := T.coord hq hx
  have hz' := hz z (Cong.refl _ _)
  refine ⟨_, ⟨hx, y, hy, rfl⟩, z, hz', inM_trans hz'.2 (InM.of_dvd (dvd_thick T.κ hq.1.ne') ?_)⟩
  rw [show (T.b * c₀ * e) • iq w = T.b • e • c₀ • iq w by
    rw [smul_smul, smul_smul]; congr 1; ring]
  exact inM_trans (v_pow_cong hθ hy1 _) (by rw [← smul_sub]; exact (inM_trans hy2 h1).nsmul _)

/-- The data at one modulus. -/
theorem part (S : NilSys q₀ (radOf Ω L.π) r M.n) (hS : S.co0 = L.φ) (hN : totRank r S.D = N)
    {K : ℕ → Subgroup (SuperApproximation.gen Ω)} {N' c₀ : ℕ} (hK : KFam (moduli q₀) K N')
    (hKO : Shared.RedFam (rho M) K) (hc₀ : 0 < c₀)
    (hfill : ∀ q ∈ moduli q₀, ∀ w : Fin M.n → ℤ, ∃ g, M.IsVec q (fun i => (c₀ : ℚ) * w i) g)
    {q e : ℕ} (hq : q ∈ moduli q₀) (he : e ∣ thick T.κ q) {Y : Set (SuperApproximation.gen Ω)}
    (hY : CoversIn (M.kA e) (M.kA (thick T.κ q)) Y) :
    Nonempty (RetPart' M.kA K T.κ r S.D S.s M.n T.c₁ T.B (S.M 0 * (T.b * c₀)) T.b q e Y) := by
  have hθ := thick_mem T.κ hq
  have := hK.fin q hq
  have he0 : 0 < e := (mem_moduli_of_dvd hθ he).1
  have hb := T.b_pos
  have hwit : ∀ x z, CoordAt C q x z → Wit (rho M) (radOf Ω L.π) q 0 x (C.emb (zq z)) :=
    fun x z h => ⟨C.mem _, C.int_exp z, h.1⟩
  refine ⟨⟨T.H q, Shared.AffModel.kA_le_kH hθ, q, hq.1,
    (S.tower (rho M) hq (K := K q ⊓ T.H q) fun g hg => (hKO q hq g).1 hg.1).inf _ inf_le_right,
    inf_le_right, T.X q Y, ?_, ?_,
    S.M 0 * (T.b * c₀ * e), Nat.mul_pos (S.M_pos 0) (by positivity),
    S.fills hq fun w => ?_, ?_, le_of_eq (by ring)⟩⟩
  · rintro _ ⟨-, y, hy, rfl⟩; exact pow_mem_ball' hy _
  · rintro x ⟨hx, -⟩
    obtain ⟨z, hz⟩ := T.coord hq hx
    exact ⟨⟨_, hwit x z (hz z (Cong.refl _ _))⟩, T.U_le q hx⟩
  · obtain ⟨x, hx, z, hz, h⟩ := T.fills hq he (hfill _ hθ) hY w
    refine ⟨x, hx, _, hwit x z hz, ?_⟩
    rw [hS]; exact h.nsmul _
  · rw [hN]; exact T.size hq fun g => (hKO q hq g).2

end GSys

end

end ProductTheory.Ret.Loc
