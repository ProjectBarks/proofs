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

public import SuperApproximation.Nori.Mod

/-!
# Nori's theorem for the adjoint model

For large `p`, a group of automorphisms of a factor `e` of `𝔤` modulo `p` that passes the
test `CritM` and is normalized by a spanning group contains every element of order `p`
supported on `e`.
-/

@[expose] public section

set_option linter.all false

namespace StrongApprox

open Finset Matrix Filter
open Shared (QMat QVec LieModel killing redM redV)
open Calculus.Ad (vec_eq_sum mat_eq_sum mat_ext)
open ProductTheory (MGrp lie)
open Expansion (zred)
open Aut (glue glue_l glue_r glue_mul glue_self ext_cut)
open Idem (sp mem_sp')

noncomputable section

/-! ### Statements modulo `p` -/

/-- The elements of `H` of order dividing `p`. -/
def unipM {D p : ℕ} (H : Set (Mat D (ZMod p))) : Set (Mat D (ZMod p)) := {u ∈ H | u ^ p = 1}

/-- `G` normalizes `H`. -/
def NormM {D : ℕ} {R : Type} [CommRing R] (G H : Set (Mat D R)) : Prop :=
  ∀ g ∈ G, ∀ g', g * g' = 1 → ∀ h ∈ H, g * h * g' ∈ H

theorem normM_self {D : ℕ} {R : Type} [Field R] {G : Set (Mat D R)} (hG : MGrp G) : NormM G G :=
  fun g hg g' h1 h hh => by
    obtain ⟨b, hb, e⟩ := hG.inv g hg
    rw [ProductTheory.inv_unique h1 e]
    exact hG.mul _ (hG.mul _ hg _ hh) _ hb

/-- `H` is a subgroup of `G ⊆ autEM e`, normalized by `G`, and `G` spans. -/
structure PairM (𝔤 : LieModel) {p : ℕ} [Fact p.Prime] (e : Mat 𝔤.D (ZMod p)) (G H : Set (Mat 𝔤.D (ZMod p))) :
    Prop where
  idem : IdemM 𝔤 e
  grpG : MGrp G
  grpH : MGrp H
  sub : G ⊆ autEM 𝔤 e
  le : H ⊆ G
  norm : NormM G H
  spans : SpansM 𝔤 e G

theorem PairM.self {𝔤 : LieModel} {p : ℕ} [Fact p.Prime] {e : Mat 𝔤.D (ZMod p)} {G : Set (Mat 𝔤.D (ZMod p))}
    (he : IdemM 𝔤 e) (hG : MGrp G) (hs : G ⊆ autEM 𝔤 e) (hsp : SpansM 𝔤 e G) : PairM 𝔤 e G G :=
  ⟨he, hG, hG, hs, subset_rfl, normM_self hG, hsp⟩

/-- The consequences of Nori's theorem at the prime `p`. -/
structure NoriAt (𝔤 : LieModel) (p : ℕ) [Fact p.Prime] : Prop where
  gt : 𝔤.D < p
  /-- Restriction to a factor. -/
  cut : ∀ e, IdemM 𝔤 e → ∀ g ∈ autM 𝔤 p, cutM e g ∈ autEM 𝔤 e ∧ g * e = e * g ∧
    wvM 𝔤 (cutM e g) = e *ᵥ wvM 𝔤 g
  /-- Nori's theorem. -/
  full : ∀ e G H, PairM 𝔤 (p := p) e G H → CritM 𝔤 e H → unipM (autEM 𝔤 e) ⊆ H
  /-- Simplicity on a primitive factor. -/
  simple : ∀ e G H, PairM 𝔤 (p := p) e G H → Expansion.Prim (zred 𝔤 p) e → CritM 𝔤 e G →
    unipM (autEM 𝔤 e) ⊆ H ∨ H ⊆ {1}
  /-- Nontriviality. -/
  big : ∀ e G, PairM 𝔤 (p := p) e G G → e ≠ 0 → CritM 𝔤 e G →
    (∃ u ∈ unipM G, u ≠ 1) ∧ ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g
  /-- Invariant subspaces. -/
  ideal : ∀ e G, PairM 𝔤 (p := p) e G G → ∀ I : Set (Vec 𝔤.D (ZMod p)),
    (∀ x ∈ I, e *ᵥ x = x) → (∀ g ∈ G, ∀ x ∈ I, g *ᵥ x ∈ I) →
    ∃ f, IdemM 𝔤 f ∧ e * f = f ∧ ∀ x, x ∈ Submodule.span (ZMod p) I ↔ f *ᵥ x = x

/-! ### Characteristic zero -/

section Char0
variable {𝔤 : LieModel} {K : Type} [Field K] [CharZero K]

theorem exists_basis_sub {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {S : Set V} {T : Submodule K V} (h : Submodule.span K S = T) :
    ∃ y : Fin (Module.finrank K T) → V, (∀ i, y i ∈ S) ∧ LinearIndependent K y := by
  subst h
  obtain ⟨y, h1, -, h2⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  exact ⟨y, h1, h2⟩

theorem Crit.of_prim {e : Mat 𝔤.D K} (he : Idem e)
    (hp : ∀ f, Idem f → f * e = 0 ∨ f * e = e) {H : Set (Mat 𝔤.D K)}
    (h : ∃ g ∈ H, e *ᵥ wv g ≠ 0) : Crit e H := fun f hf hef h0 => by
  obtain ⟨g, hg, hne⟩ := h
  rcases hp f hf with h1 | h1 <;> rw [comm_ZK hf.mem he.mem, hef] at h1
  · exact h1
  · exact absurd (h1 ▸ h0 g hg) hne

theorem eq_one_of_fix {e m : Mat 𝔤.D K} (he : Idem e) (hm : m ∈ AutE e)
    {S : Set (Vec 𝔤.D K)} (hS : ∀ x, e *ᵥ x ∈ Submodule.span K S)
    (hfix : ∀ x ∈ S, m *ᵥ x = x) : m = 1 := by
  have h1 : e * m = e * 1 := by
    rw [← hm.1.comm he.mem, mul_one]
    refine mat_ext fun x => ?_
    rw [← mulVec_mulVec]
    exact (Submodule.span_le.2 hfix : _ ≤ LinearMap.eqLocus m.mulVecLin LinearMap.id) (hS x)
  exact ext_cut h1 (hm.2.trans (mul_one _).symm)

theorem nil_conj {g g' u : Mat 𝔤.D K} (h1 : g * g' = 1) (hu : (u - 1) ^ 𝔤.D = 0) :
    (g * u * g' - 1) ^ 𝔤.D = 0 := by
  have : g * u * g' - 1 = g * (u - 1) * g' := by rw [mul_sub, sub_mul, mul_one, h1]
  rw [this, conj_pow' h1, hu]; simp

theorem cut_eq_of_zero {f u : Mat 𝔤.D K} (hf : Idem f) (hu : Aut u) (hn : (u - 1) ^ 𝔤.D = 0)
    (h0 : f *ᵥ Lg u = 0) : f * u = f := by
  obtain ⟨u', h1, -, -⟩ := hu.exists_inv
  obtain ⟨hx, hE⟩ := hu.unip h1 hn
  rw [← hE, ← (hx.cut hf).2, h0, E_zero, mul_one]

end Char0

/-! ### Transfer -/

namespace UP
variable {W : UP} {D : ℕ} {𝔤 : LieModel}

theorem ev_imp {P Q : ℕ → Prop} : (W.Ev P → W.Ev Q) ↔ W.Ev fun n => P n → Q n :=
  Ultrafilter.eventually_imp.symm

theorem ev_and {P Q : ℕ → Prop} : (W.Ev P ∧ W.Ev Q) ↔ W.Ev fun n => P n ∧ Q n :=
  eventually_and.symm

theorem ev_allM {A : ∀ n, Set (Mat D (W.F n))} {P : ∀ n, Mat D (W.F n) → Prop}
    (h : ∀ a, W.m D a ∈ W.SM A → W.Ev fun n => P n (a n)) :
    W.Ev fun n => ∀ a ∈ A n, P n a :=
  ev_all fun a => ev_imp.1 fun ha => h a (mem_SM.2 ha)

theorem of_ev_allM {A : ∀ n, Set (Mat D (W.F n))} {P : ∀ n, Mat D (W.F n) → Prop}
    (h : W.Ev fun n => ∀ a ∈ A n, P n a) {a : ∀ n, Mat D (W.F n)} (ha : W.m D a ∈ W.SM A) :
    W.Ev fun n => P n (a n) := (h.and (mem_SM.1 ha)).mono fun _ x => x.1 _ x.2

theorem v_zero_iff {a : ∀ n, Vec D (W.F n)} : W.v a = 0 ↔ W.Ev fun n => a n = 0 := by
  rw [← v_zero, v_eq]

theorem m_ne_zero {a : ∀ n, Mat D (W.F n)} : W.m D a ≠ 0 ↔ W.Ev fun n => a n ≠ 0 := by
  rw [Ne, m_zero, ← Ultrafilter.eventually_not]

theorem nil_iff {a : ∀ n, Mat D (W.F n)} :
    (W.m D a - 1) ^ D = 0 ↔ W.Ev fun n => a n ^ W.p n = 1 := by
  rw [← m_one', ← m_sub, ← m_pow, m_zero]
  constructor
  · intro h; filter_upwards [h, W.ev_gt D] with n h1 h2 using pow_p_of_nil h2.le h1
  · exact fun h => h.mono fun _ h => nil_of_pow_p h

theorem mem_unip {A : ∀ n, Set (Mat D (W.F n))} {u : Mat D W.K} :
    u ∈ W.SM (fun n => unipM (A n)) ↔ u ∈ W.SM A ∧ (u - 1) ^ D = 0 := by
  obtain ⟨a, rfl⟩ := m_surj u
  rw [mem_SM, mem_SM, nil_iff, ev_and]; rfl

theorem ev_mgrp {A : ∀ n, Set (Mat D (W.F n))} (hA : MGrp (W.SM A)) :
    W.Ev fun n => MGrp (A n) := by
  have h1 : W.Ev fun n => (1 : Mat D (W.F n)) ∈ A n := (mem_SM (a := fun _ => 1)).1
    (by rw [m_one']; exact hA.one)
  have h2 : W.Ev fun n => ∀ a ∈ A n, ∀ b ∈ A n, a * b ∈ A n :=
    ev_allM fun a ha => ev_allM fun b hb => mem_SM.1 (by rw [m_mul]; exact hA.mul _ ha _ hb)
  have h3 : W.Ev fun n => ∀ a ∈ A n, ∃ b ∈ A n, a * b = 1 := ev_allM fun a ha => by
    obtain ⟨_, ⟨b, hb, rfl⟩, e⟩ := hA.inv _ ha
    rw [← m_mul, m_one] at e
    exact (hb.and e).mono fun n x => ⟨b n, x⟩
  filter_upwards [h1, h2, h3] with n h1 h2 h3 using ⟨h1, h2, h3⟩

theorem norm_of_ev {G H : ∀ n, Set (Mat D (W.F n))} (h : W.Ev fun n => NormM (G n) (H n)) :
    NormM (W.SM G) (W.SM H) := by
  rintro _ ⟨g, hg, rfl⟩ g' h1 _ ⟨a, ha, rfl⟩
  obtain ⟨g', rfl⟩ := m_surj g'
  rw [← m_mul, m_one] at h1
  rw [← m_mul, ← m_mul, mem_SM]
  filter_upwards [h, hg, h1, ha] with n h hg h1 ha using h _ hg _ h1 _ ha

theorem sub_autE {e : ∀ n, Mat 𝔤.D (W.F n)} {G : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (h : W.Ev fun n => G n ⊆ autEM 𝔤 (e n)) : W.SM G ⊆ AutE (W.m _ e) :=
  SM_autE e ▸ SM_mono h

theorem ev_ex_pow {a : ∀ n, Mat D (W.F n)} (ha : (W.m D a - 1) ^ D = 0) :
    W.Ev fun n => ∀ k : ℕ, ex ((k : W.F n) • lg (a n)) = a n ^ k := by
  have hx := lg_pow ha
  have h0 : W.Ev fun n => ex ((0 : W.F n) • lg (a n)) = 1 := by
    rw [← m_one, m_ex, m_smul, show W.π (fun _ => 0) = 0 from map_zero _, zero_smul, ex_zero]
  have h1 : W.Ev fun n => ∀ t : W.F n,
      ex ((t + 1) • lg (a n)) = ex (t • lg (a n)) * a n := ev_all fun t => m_eq.1 (by
    rw [ m_mul, m_ex, m_ex, m_smul, m_smul, m_lg,
      show W.π (fun n => t n + 1) = W.π t + 1 by rw [← map_one W.π]; exact map_add _ _ _,
      add_smul, one_smul, ex_add ((Commute.refl _).smul_left _) (smul_pow_D hx _) hx, ex_lg ha])
  filter_upwards [h0, h1] with n h0 h1 k
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [Nat.cast_succ, h1, ih, pow_succ]

/-- The logarithms of the unipotent elements. -/
def logs (H : ∀ n, Set (Mat 𝔤.D (W.F n))) : Set (Vec 𝔤.D W.K) :=
  Lg '' W.SM fun n => unipM (H n)

theorem logs_spec {e : Mat 𝔤.D W.K} (he : Idem e) {H : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (hH : W.SM H ⊆ AutE e) {x : Vec 𝔤.D W.K} (hx : x ∈ logs H) :
    Nil x ∧ E x ∈ W.SM H ∧ e *ᵥ x = x := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨hu, hn⟩ := mem_unip.1 hu
  obtain ⟨h1, h2, h3⟩ := AutE.unip he (hH hu) hn
  exact ⟨h1, by rw [h2]; exact hu, h3⟩

/-- The core applied to logarithms. -/
theorem core_up {e : Mat 𝔤.D W.K} (he : Idem e) {G H : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (hH : W.Ev fun n => MGrp (H n)) (hG : W.SM G ⊆ AutE e) (hHA : W.SM H ⊆ AutE e)
    (hn : NormM (W.SM G) (W.SM H)) (hsp : Spans e (W.SM G)) (hC : Crit e (W.SM H))
    (x : Vec 𝔤.D W.K) : e *ᵥ x ∈ Submodule.span W.K (logs H) := by
  refine core he hsp (fun g hg => (hG hg).1) (fun g hg => (hHA hg).1) hn
    (fun x hx => (logs_spec he hHA hx).2.2) ?_ ?_ hC x
  · intro g hg x hx
    obtain ⟨hx, hE, -⟩ := logs_spec he hHA hx
    obtain ⟨g', h1, -, -⟩ := (hG hg).1.exists_inv
    obtain ⟨h2, h3⟩ := hx.conj (hG hg).1.toIsHom h1
    refine ⟨E (g *ᵥ x), mem_unip.2 ⟨?_, ex_sub_pow h2⟩, h2.lg⟩
    rw [h3]; exact hn g hg g' h1 _ hE
  · intro f hf _ h0 g hg h hh
    obtain ⟨f, rfl⟩ := m_surj f
    obtain ⟨g, hg, rfl⟩ := hg
    obtain ⟨h, hh, rfl⟩ := hh
    have hcomm : W.Ev fun n => ∀ a ∈ H n, a * f n = f n * a := ev_allM fun a ha => by
      rw [← m_eq, m_mul, m_mul]; exact (hHA ha).1.comm hf.mem
    have hkill : W.Ev fun n => ∀ u ∈ unipM (H n), f n * u = f n := ev_allM fun u hu => by
      obtain ⟨hu1, hu2⟩ := mem_unip.1 hu
      rw [← m_eq, m_mul]; exact cut_eq_of_zero hf (hHA hu1).1 hu2 (h0 _ ⟨_, hu, rfl⟩)
    have hid : W.Ev fun n => f n * f n = f n := m_eq.1 (by rw [m_mul]; exact hf.idem)
    rw [← m_pow, ← m_pow, ← m_mul, ← m_mul, ← m_mul, ← m_mul, m_eq]
    filter_upwards [hH, hcomm, hkill, hid, hg, hh, W.ev_gt 𝔤.D] with n h1 h2 h3 h4 h5 h6 h7
    exact jordan_cut h7.le h1 h4 h2 (fun u hu hu' => h3 u ⟨hu, hu'⟩) h5 h6

/-- If the logarithms span, the group contains all unipotent elements. -/
theorem full_up {e : ∀ n, Mat 𝔤.D (W.F n)} (he : Idem (W.m _ e))
    {H : ∀ n, Set (Mat 𝔤.D (W.F n))} (hH : W.Ev fun n => MGrp (H n))
    (hHA : W.Ev fun n => H n ⊆ autEM 𝔤 (e n))
    (hS : ∀ x, W.m _ e *ᵥ x ∈ Submodule.span W.K (logs H)) :
    W.Ev fun n => unipM (autEM 𝔤 (e n)) ⊆ H n := by
  have hsub := sub_autE hHA
  have hspan : Submodule.span W.K (logs H) = sp (W.m _ e) := le_antisymm
    (Submodule.span_le.2 fun x hx => he.mem_sp.2 (logs_spec he hsub hx).2.2)
    (by rintro _ ⟨x, rfl⟩; exact hS x)
  obtain ⟨y, hy, hli⟩ := exists_basis_sub hspan
  have hA : W.Ev fun n => MGrp (autEM 𝔤 (e n)) := ev_mgrp (by rw [SM_autE]; exact mgrp_autE he)
  have hup : W.Bnd (fun n => (autEM 𝔤 (e n)).ncard) (Module.finrank W.K (sp (W.m _ e))) := by
    refine bd_mat ?_
    rw [SM_autE]
    have : fl '' AutE (W.m _ e) = ProductTheory.cs (AutE (W.m _ e)) :=
      Set.ext fun x => ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun h => ⟨ufl x, h, rfl⟩⟩
    rw [this]; exact mdim_autE he (mgrp_autE he) subset_rfl
  choose u hu hyu using hy
  choose a ha hau using fun i => (hu i)
  have hnil : ∀ i, (W.m _ (a i) - 1) ^ 𝔤.D = 0 := fun i => (mem_unip.1 (hau i ▸ hu i)).2
  have hlg : ∀ i, lg (W.m _ (a i)) = ad 𝔤 W.K (y i) := fun i => by
    rw [← hyu i, ← hau i]
    obtain ⟨hx, hE, -⟩ := AutE.unip he (hsub (mem_unip.1 (hau i ▸ hu i)).1) (hnil i)
    conv_lhs => rw [← hE]
    exact lg_ex hx
  obtain ⟨hpoly, hdim⟩ := not_dimLt_exProd (y := fun i => lg (W.m _ (a i)))
    (by simp only [hlg]; exact hli.map' (ad 𝔤 W.K) (LinearMap.ker_eq_bot.2 ad_inj))
    fun i => lg_pow (hnil i)
  obtain ⟨C, hC⟩ := ge_of_image (g := fun n t => fl (exProd (fun i => lg (a i n)) t))
    (fun t => by
      change fl _ = fl (W.m _ fun n => exProd (fun i => lg (a i n)) (t n))
      rw [m_exProd fun i n => lg (a i n)]; simp only [m_lg]) hpoly hdim
  have hmem : W.Ev fun n => ∀ i, a i n ∈ H n ∧ ∀ k : ℕ, ex ((k : W.F n) • lg (a i n)) = a i n ^ k :=
    eventually_all.2 fun i => ((ha i).mono fun _ h => h.1).and (ev_ex_pow (hnil i))
  filter_upwards [hC, hup.lt C, hmem, hH, hHA, hA] with n hC hlt hmem hH hHA hA u ⟨hu, hup⟩
  by_contra hn
  have h1 := card_mul_le hH hA hHA hu hup hn
  have h2 : (Set.range fun t => fl (exProd (fun i => lg (a i n)) t)).ncard ≤ (H n).ncard := by
    rw [show (fun t => fl (exProd (fun i => lg (a i n)) t)) =
      fl ∘ exProd (fun i => lg (a i n)) from rfl, Set.range_comp,
      Set.ncard_image_of_injective _ fl_inj]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨t, rfl⟩
    refine exProd_mem hH fun i => ?_
    rw [← ZMod.natCast_zmod_val (t i), (hmem i).2]
    exact MGrp_pow hH (hmem i).1 _
  have h3 := Nat.mul_le_mul_left C h1
  have h4 := Nat.mul_le_mul_left (W.p n) (hC.trans (Nat.mul_le_mul_left C h2))
  rw [pow_succ'] at hlt
  rw [mul_left_comm] at h3
  omega

/-! ### The consequences along an ultraproduct -/

theorem pair_up {e : ∀ n, Mat 𝔤.D (W.F n)} {G H : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (h : W.Ev fun n => PairM 𝔤 (e n) (G n) (H n)) :
    Idem (W.m _ e) ∧ MGrp (W.SM G) ∧ W.SM G ⊆ AutE (W.m _ e) ∧ W.SM H ⊆ AutE (W.m _ e) ∧
      NormM (W.SM G) (W.SM H) ∧ Spans (W.m _ e) (W.SM G) := by
  have hG := sub_autE (h.mono fun _ h => h.sub)
  exact ⟨idem_iff.2 (h.mono fun _ h => h.idem), mgrp_SM (h.mono fun _ h => h.grpG), hG,
    (SM_mono (h.mono fun _ h => h.le)).trans hG, norm_of_ev (h.mono fun _ h => h.norm),
    spans_iff.2 (h.mono fun _ h => h.spans)⟩

theorem full_pair {e : ∀ n, Mat 𝔤.D (W.F n)} {G H : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (h : W.Ev fun n => PairM 𝔤 (e n) (G n) (H n)) (hC : Crit (W.m _ e) (W.SM H)) :
    W.Ev fun n => unipM (autEM 𝔤 (e n)) ⊆ H n := by
  obtain ⟨he, -, hG, hH, hn, hsp⟩ := pair_up h
  have hH' := h.mono fun _ h => h.grpH
  exact full_up he hH' (h.mono fun _ h => h.le.trans h.sub) (core_up he hH' hG hH hn hsp hC)

theorem ev_cut (e : ∀ n, Mat 𝔤.D (W.F n)) : W.Ev fun n => IdemM 𝔤 (e n) →
    ∀ g ∈ autM 𝔤 (W.p n), cutM (e n) g ∈ autEM 𝔤 (e n) ∧ g * e n = e n * g ∧
      wvM 𝔤 (cutM (e n) g) = e n *ᵥ wvM 𝔤 g := ev_imp.1 fun h => by
  have he := idem_iff.2 h
  refine ev_allM (A := fun n => autM 𝔤 (W.p n)) fun g hg => ?_
  have hg := aut_iff.2 (mem_SM.1 hg)
  refine ev_and.1 ⟨autE_iff.1 (by rw [m_cut]; exact cut_mem he hg), ev_and.1 ⟨?_, ?_⟩⟩
  · rw [← m_eq, m_mul, m_mul]; exact hg.comm he.mem
  · rw [← v_eq, v_wv, m_cut, m_mulVec, v_wv]; exact wv_glue he hg

theorem ev_simple {e : ∀ n, Mat 𝔤.D (W.F n)} {G H : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (h : W.Ev fun n => PairM 𝔤 (e n) (G n) (H n))
    (hp : W.Ev fun n => Expansion.Prim (zred 𝔤 (W.p n)) (e n)) (hC : Crit (W.m _ e) (W.SM G)) :
    W.Ev fun n => unipM (autEM 𝔤 (e n)) ⊆ H n ∨ H n ⊆ {1} := by
  obtain ⟨he, hGG, hG, hH, hn, hsp⟩ := pair_up h
  by_cases hex : ∃ g ∈ W.SM H, W.m _ e *ᵥ wv g ≠ 0
  · refine (full_pair h (Crit.of_prim he (fun f hf => ?_) hex)).mono fun _ h => Or.inl h
    obtain ⟨f, rfl⟩ := m_surj f
    rw [← m_mul, m_zero, m_eq, ← Ultrafilter.eventually_or]
    exact (hp.and (idem_iff.1 hf)).mono fun _ x => x.1.2.2 _ x.2
  push Not at hex
  have h0 : ∀ g ∈ W.SM H, wv g = 0 := fun g hg => AutE.wv_fix he (hH hg) ▸ hex g hg
  have hS := core_up he (h.mono fun _ h => h.grpG) hG hG (normM_self hGG) hsp hC
  refine (ev_allM (P := fun _ m => m ∈ ({1} : Set _)) fun m hm => ?_).mono fun _ h => Or.inr h
  refine m_one.1 (eq_one_of_fix he (hH hm) hS fun x hx => ?_)
  obtain ⟨hx, hE, -⟩ := logs_spec he hG hx
  have hH' := mgrp_SM (h.mono fun _ h => h.grpH)
  obtain ⟨m', hm', h1⟩ := hH'.inv _ hm
  refine fix_of_comm (fun g hg => (hG hg).1) (hH hm).1 h1 (fun g hg g' h2 => ?_)
    (mem_lie_of_ex hx fun t => MGrp_pow hGG hE t)
  rw [mul_assoc, mul_assoc, ← mul_assoc g]
  exact h0 _ (hH'.mul _ hm _ (hn g hg g' h2 _ hm'))

theorem ev_big {e : ∀ n, Mat 𝔤.D (W.F n)} {G : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (h : W.Ev fun n => PairM 𝔤 (e n) (G n) (G n)) (hne : W.m _ e ≠ 0)
    (hC : Crit (W.m _ e) (W.SM G)) :
    W.Ev fun n => (∃ u ∈ unipM (G n), u ≠ 1) ∧ ∃ g ∈ G n, ∃ h ∈ G n, g * h ≠ h * g := by
  obtain ⟨he, hGG, hG, -, hn, hsp⟩ := pair_up h
  have hS := core_up he (h.mono fun _ h => h.grpG) hG hG hn hsp hC
  refine ev_and.1 ⟨?_, ?_⟩
  · obtain ⟨x, hx, hx0⟩ : ∃ x ∈ logs G, x ≠ 0 := by
      by_contra hc; push Not at hc
      exact hne (he.eq_zero fun x => (Submodule.span_le.2 (fun y hy => hc y hy) :
        _ ≤ (⊥ : Submodule W.K _)) (hS x))
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨a, ha, rfl⟩ := hu
    have : W.m _ a ≠ 1 := by
      rintro h1
      obtain ⟨hx, hE, -⟩ := AutE.unip he (hG (mem_unip.1 ⟨a, ha, rfl⟩).1)
        (mem_unip.1 ⟨a, ha, rfl⟩).2
      exact hx0 (by rw [h1, ← E_zero, Lg, E, lg_ex (by rw [map_zero]; exact pow_D IsNilpotent.zero),
        pr_ad])
    rw [Ne, m_one, ← Ultrafilter.eventually_not] at this
    exact (ha.and this).mono fun n x => ⟨a n, x⟩
  · have : ¬ W.Ev fun n => ∀ g ∈ G n, ∀ h ∈ G n, g * h = h * g := fun hc => hne (by
      have := core he (H := W.SM G) (S := ∅) hsp (fun g hg => (hG hg).1)
        (fun g hg => (hG hg).1) hn (by simp) (by simp) ?_ hC
      · exact he.eq_zero fun x => by simpa using this x
      rintro f - - - _ ⟨g, hg, rfl⟩ _ ⟨k, hh, rfl⟩
      rw [← m_pow, ← m_pow, ← m_mul, ← m_mul, m_eq.2]
      filter_upwards [hc, hg, hh, h] with n h1 h2 h3 h4
      rw [h1 _ (MGrp_pow h4.grpG h2 _) _ (MGrp_pow h4.grpG h3 _)])
    exact (Ultrafilter.eventually_not.2 this).mono fun n h => by push Not at h; exact h

theorem ev_ideal {e : ∀ n, Mat 𝔤.D (W.F n)} {G : ∀ n, Set (Mat 𝔤.D (W.F n))}
    (h : W.Ev fun n => PairM 𝔤 (e n) (G n) (G n)) (I : ∀ n, Set (Vec 𝔤.D (W.F n))) :
    W.Ev fun n => (∀ x ∈ I n, e n *ᵥ x = x) → (∀ g ∈ G n, ∀ x ∈ I n, g *ᵥ x ∈ I n) →
      ∃ f, IdemM 𝔤 f ∧ e n * f = f ∧
        ∀ x, x ∈ Submodule.span (W.F n) (I n) ↔ f *ᵥ x = x := ev_imp.1 fun h1 => ev_imp.1 fun h2 => by
  obtain ⟨he, -, -, -, -, hsp⟩ := pair_up h
  obtain ⟨f, hf, hef, H⟩ := hsp.idem he (S := W.S I)
    (by rintro _ ⟨x, hx, rfl⟩
        change W.m _ e *ᵥ W.v x = W.v x
        rw [← m_mulVec, v_eq]; exact (h1.and hx).mono fun _ h => h.1 _ h.2)
    (by rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
        change W.m _ g *ᵥ W.v x ∈ _
        rw [← m_mulVec, mem_S]
        filter_upwards [h2, hg, hx] with n h1 h2 h3 using h1 _ h2 _ h3)
  obtain ⟨f, rfl⟩ := m_surj f
  have h3 : W.Ev fun n => ∀ x, x ∈ Submodule.span (W.F n) (I n) ↔ f n *ᵥ x = x :=
    ev_all fun x => by
    have := H (W.v x)
    rw [mem_span_v, ← m_mulVec, v_eq] at this
    exact ((ev_imp.1 this.1).and (ev_imp.1 this.2)).mono fun _ h => ⟨h.1, h.2⟩
  rw [← m_mul, m_eq] at hef
  filter_upwards [idem_iff.1 hf, hef, h3] with n h1 h2 h3 using ⟨f n, h1, h2, h3⟩

end UP

open UP in
theorem large_nori (𝔤 : LieModel) : Large fun p => ∀ [Fact p.Prime], NoriAt 𝔤 p :=
  large_of_up fun W => by
  have h1 : W.Ev fun n => ∀ e, IdemM 𝔤 e → ∀ g ∈ autM 𝔤 (W.p n), cutM e g ∈ autEM 𝔤 e ∧
      g * e = e * g ∧ wvM 𝔤 (cutM e g) = e *ᵥ wvM 𝔤 g := ev_all fun e => ev_cut e
  have h2 : W.Ev fun n => ∀ e G H, PairM 𝔤 e G H → CritM 𝔤 e H → unipM (autEM 𝔤 e) ⊆ H :=
    ev_all fun e => ev_all fun G => ev_all fun H => ev_imp.1 fun h => ev_imp.1 fun hC =>
      full_pair h (crit_iff.2 hC)
  have h3 : W.Ev fun n => ∀ e G H, PairM 𝔤 e G H → Expansion.Prim (zred 𝔤 (W.p n)) e →
      CritM 𝔤 e G → unipM (autEM 𝔤 e) ⊆ H ∨ H ⊆ {1} :=
    ev_all fun e => ev_all fun G => ev_all fun H => ev_imp.1 fun h => ev_imp.1 fun hp =>
      ev_imp.1 fun hC => ev_simple h hp (crit_iff.2 hC)
  have h4 : W.Ev fun n => ∀ e G, PairM 𝔤 e G G → e ≠ 0 → CritM 𝔤 e G →
      (∃ u ∈ unipM G, u ≠ 1) ∧ ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g :=
    ev_all fun e => ev_all fun G => ev_imp.1 fun h => ev_imp.1 fun hne =>
      ev_imp.1 fun hC => ev_big h (m_ne_zero.2 hne) (crit_iff.2 hC)
  have h5 : W.Ev fun n => ∀ e G, PairM 𝔤 e G G → ∀ I : Set (Vec 𝔤.D (W.F n)),
      (∀ x ∈ I, e *ᵥ x = x) → (∀ g ∈ G, ∀ x ∈ I, g *ᵥ x ∈ I) →
      ∃ f, IdemM 𝔤 f ∧ e * f = f ∧ ∀ x, x ∈ Submodule.span (W.F n) I ↔ f *ᵥ x = x :=
    ev_all fun e => ev_all fun G => ev_imp.1 fun h => ev_all fun I => ev_ideal h I
  filter_upwards [W.ev_gt 𝔤.D, h1, h2, h3, h4, h5] with n h0 h1 h2 h3 h4 h5
  exact fun {_} => ⟨h0, h1, h2, h3, h4, h5⟩

end

end StrongApprox
