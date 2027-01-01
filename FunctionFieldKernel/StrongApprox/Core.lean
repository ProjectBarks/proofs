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

public import FunctionFieldKernel.StrongApprox.Expand
public import FunctionFieldKernel.StrongApprox.Factor
public import FunctionFieldKernel.Approx.Link
public import FunctionFieldKernel.Contracts

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace StrongApproximation

open KernelCore KernelCore.Approx
open KernelCore.Algebra (Q sc Bd coord ofCoord coord_sub coord_ofCoord emb pi Splits norm_pi_pos
  norm_pi_lt nsub_le_of)

/-! # Strong approximation for the standard order -/

/-- A normal subgroup of `SL₂(F)` not contained in the center is everything. -/
theorem eq_top_of_normal {F : Type} [Field F] [Infinite F]
    (N : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) [N.Normal]
    {g : Matrix.SpecialLinearGroup (Fin 2) F} (hg : g ∈ N)
    (hc : g ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) : N = ⊤ := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha0, ha1, ha2⟩ := ha
  have hsq : a ^ 2 ≠ 1 := fun h => (sq_eq_one_iff.1 h).elim ha1 ha2
  have := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' (F := F) ⟨a, ha0, hsq⟩
  let π := QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
  have : (N.map π).Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective _)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map π) with h | h
  · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
    exact absurd (h hg) hc
  · have hsup : N ⊔ Subgroup.center _ = ⊤ := by
      rw [← QuotientGroup.ker_mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)),
        ← Subgroup.comap_map_eq, h, Subgroup.comap_top]
    refine eq_top_iff.2 ?_
    rw [← Matrix.SL2.commutator_eq_top ha0 hsq, commutator_def]
    calc ⁅(⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)), ⊤⁆ =
          ⁅N ⊔ Subgroup.center _, ⊤⁆ := by rw [hsup]
      _ = ⁅N, ⊤⁆ ⊔ ⁅Subgroup.center _, ⊤⁆ := Subgroup.commutator_sup_right _ _ _
      _ ≤ N := by
        rw [Subgroup.commutator_center_left, sup_bot_eq]; exact Subgroup.commutator_le_left _ _

section Field

variable {F : Type} [Field F] [NeZero (2 : F)] {a b : F}

theorem pure_zero : pure (0 : Q F a b) = 0 := by ext <;> simp

theorem eq_sc_of_pure {x : Q F a b} (h : pure x = 0) : x = sc x.re := by
  conv_lhs => rw [← sc_add_pure x, h, add_zero]

theorem exists_pure_pow (x : Q F a b) (n : ℕ) : ∃ r : F, pure (x ^ n) = r • pure x :=
  ⟨_, pure_pow x n⟩

theorem pure_ne_of_trd (g : SL1 a b) (h : trd g.val ^ 2 ≠ 4) : pure g.val ≠ 0 := fun h0 => h (by
  have := g.norm_eq
  rw [eq_sc_of_pure h0, KernelCore.Algebra.nrd_sc] at this
  rw [trd]; linear_combination 4 * this)

theorem not_comm_pow {s x : Q F a b} {n : ℕ} (hx : pure (x ^ n) ≠ 0)
    (h : ¬ Commute s x) : ¬ Commute s (x ^ n) := fun hc => h (by
  obtain ⟨r, hr⟩ := exists_pure_pow x n
  have hr0 : r ≠ 0 := fun e => hx (by rw [hr, e, zero_smul])
  rw [comm_pure] at hc ⊢
  have := hc.smul_right r⁻¹
  rwa [hr, inv_smul_smul₀ hr0] at this)

theorem val_cj (s g : SL1 a b) (n : ℕ) :
    (s ^ n * g * (s ^ n)⁻¹).val - 1 = Idem.cj (s := s.val) n (g.val - 1) := by
  have h : s.val ^ n * star s.val ^ n = 1 := by
    rw [← SL1.val_inv, ← val_pow, ← val_pow, ← SL1.val_mul, inv_pow, mul_inv_cancel,
      SL1.val_one]
  rw [Idem.cj, mul_sub, sub_mul, mul_one, h, SL1.val_mul, SL1.val_mul, ← inv_pow, val_pow,
    val_pow, SL1.val_inv]

end Field

section Loc

variable {F : Type} [NormedField F] [IsUltrametricDist F] {a b : F}

theorem one_lt_trd_pow (g : SL1 a b) (h : 1 < ‖trd g.val‖) (n : ℕ) :
    1 < ‖trd (g ^ (n + 1)).val‖ := by
  have key : ∀ n : ℕ, ‖trd (g.val ^ (n + 1))‖ = ‖trd g.val‖ ^ (n + 1) ∧
      ‖trd (g.val ^ n)‖ ≤ ‖trd g.val‖ ^ n := fun n => by
    induction n with
    | zero => exact ⟨by simp, by simpa using KernelCore.Algebra.norm_two_le⟩
    | succ n ih =>
      refine ⟨?_, ih.1.le⟩
      have e : g.val ^ (n + 2) = trd g.val • g.val ^ (n + 1) - g.val ^ n := by
        rw [pow_succ, pow_succ, mul_assoc, KernelCore.Algebra.sq_eq, g.norm_eq,
          KernelCore.Algebra.sc_one, mul_sub, mul_one, mul_smul_comm]
      rw [e, KernelCore.Algebra.trd_sub, KernelCore.Algebra.trd_smul]
      have e2 : ‖trd g.val * trd (g.val ^ (n + 1))‖ = ‖trd g.val‖ ^ (n + 2) := by
        rw [norm_mul, ih.1, ← pow_succ']
      rw [KernelCore.Algebra.nsub_eq_left, e2]
      rw [e2]
      exact ih.2.trans_lt (pow_lt_pow_right₀ h (by omega))
  rw [val_pow, (key n).1]
  exact one_lt_pow₀ h n.succ_ne_zero

theorem sq_ne_four {t : F} (h : 1 < ‖t‖) : t ^ 2 ≠ 4 := fun e => by
  have : 1 < ‖t ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ h two_ne_zero
  rw [e] at this
  exact this.not_ge KernelCore.Algebra.norm_four_le

end Loc

variable {k : Type} [Field k] [FFld k] [RatF k]

/-- A sequence with ultrametrically decreasing steps converges. -/
theorem exists_lim_seq (v : Place k) (f : ℕ → Kv v)
    (h : ∀ m, ‖f (m + 1) - f m‖ ≤ ‖pi v‖ ^ m) : ∃ x, ∀ m, ‖x - f m‖ ≤ ‖pi v‖ ^ m := by
  have key : ∀ m j, ‖f (m + j) - f m‖ ≤ ‖pi v‖ ^ m := fun m j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, ← sub_add_sub_cancel _ (f (m + j))]
      exact KernelCore.Algebra.nadd_le_of ((h _).trans (pow_pi_anti v (Nat.le_add_right _ _))) ih
  have key' : ∀ m n, m ≤ n → ‖f n - f m‖ ≤ ‖pi v‖ ^ m := fun m n hmn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact key m j
  have hc : CauchySeq f := cauchySeq_of_le_geometric _ 1 (norm_pi_lt v) fun m => by
    rw [dist_comm, dist_eq_norm, one_mul]; exact h m
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, fun m => le_of_tendsto (hx.sub_const (f m)).norm
    ((Filter.eventually_ge_atTop m).mono fun n hn => key' m n hn)⟩

theorem eq_zero_of_le_pow (v : Place k) {x : Kv v} (h : ∀ m, ‖x‖ ≤ ‖pi v‖ ^ m) : x = 0 :=
  by_contra fun hx => by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hx) (norm_pi_lt v)
    exact hm.not_ge (h m)

namespace Ctx

open KernelCore.Approx.Ctx

variable {X : Ctx k} {S : Finset (Place k)}

/-- Extend a family on the places outside `S` by `1`. -/
def extOut (g : ∀ v : {v // v ∉ S}, X.Gv v.1) (v : Place k) : X.Gv v :=
  open Classical in if h : v ∉ S then g ⟨v, h⟩ else 1

theorem extOut_out (g : ∀ v : {v // v ∉ S}, X.Gv v.1) (v : {v // v ∉ S}) : extOut g v.1 = g v :=
  dite_eq_left v.2

theorem weak_sys (S : Finset (Place k)) : (X.sys S).Weak := fun V g n => by
  obtain ⟨r, hr⟩ := weak (V.map (Function.Embedding.subtype _)) (extOut g) n
  exact ⟨r, fun v hv => by
    have := hr v.1 (Finset.mem_map_of_mem _ hv)
    rwa [extOut_out] at this⟩

theorem trd_loc (v : Place k) (x : X.D) : trd (X.loc v x) = emb v (trd x) :=
  KernelCore.Algebra.trd_qmap _ _

theorem sub_of_mem_K {v : Place k} {n : ℕ} {c g : X.Gv v} (hc : c ∈ X.K v 0) (hg : g ∈ X.K v 0) :
    c⁻¹ * g ∈ X.K v n ↔ Bd (‖pi v‖ ^ n) (g.val - c.val) := inv_mul_mem_cong hc.1 hg.1

theorem exists_lim_D {v : Place k} (f : ℕ → X.Dv v)
    (h : ∀ m, Bd (‖pi v‖ ^ m) (f (m + 1) - f m)) :
    ∃ y : X.Dv v, ∀ m, Bd (‖pi v‖ ^ m) (y - f m) := by
  have key : ∀ i : Fin 4, ∃ x, ∀ m, ‖x - coord (f m) i‖ ≤ ‖pi v‖ ^ m := fun i =>
    exists_lim_seq v (fun m => coord (f m) i) fun m => by
      have := h m i; rwa [coord_sub] at this
  choose x hx using key
  exact ⟨ofCoord x, fun m i => by rw [coord_sub, coord_ofCoord]; exact hx i m⟩

theorem exists_lim_K {v : Place k} (c : ℕ → X.Gv v) (h0 : ∀ m, c m ∈ X.K v 0)
    (h1 : ∀ m, (c m)⁻¹ * c (m + 1) ∈ X.K v m) : ∃ g, ∀ m, (c m)⁻¹ * g ∈ X.K v m := by
  have h1' : ∀ m, Bd (‖pi v‖ ^ m) ((c (m + 1)).val - (c m).val) := fun m =>
    (sub_of_mem_K (h0 m) (h0 _)).1 (h1 m)
  obtain ⟨y, hy⟩ := exists_lim_D (X := X) (v := v) (fun m => (c m).val) h1'
  have hy1 : Bd 1 y := by
    have := Bd.add ((hy 0).mono (pow_pi_le_one v 0)) (h0 0).1
    rwa [sub_add_cancel] at this
  have hle : ∀ m, ‖nrd y - 1‖ ≤ ‖pi v‖ ^ m := fun m => by
    have e : nrd y - 1 = nrd (y - (c m).val) + trd ((c m).val * star (y - (c m).val)) := by
      have := KernelCore.Algebra.nrd_add (c m).val (y - (c m).val)
      rw [add_sub_cancel, (c m).norm_eq] at this
      rw [this]; ring
    rw [e]
    refine KernelCore.Algebra.nadd_le_of ((bd_nrd (X.ia v) (X.ib v) (hy m)).trans
      (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (pow_pi_le_one v m))) ?_
    have := (bd_mul (X.ia v) (X.ib v) (h0 m).1 (bd_star (hy m))).trd
    rwa [one_mul] at this
  have hn : nrd y = 1 := sub_eq_zero.1 (eq_zero_of_le_pow v hle)
  let g : X.Gv v := ⟨y, hn⟩
  have hg : g ∈ X.K v 0 := mem_K_zero.2 hy1
  exact ⟨g, fun m => (sub_of_mem_K (h0 m) hg).2 (hy m)⟩

theorem lim_sys (v : {v // v ∉ S}) : Sys.Lim (X.sys S) v := exists_lim_K

theorem pure_ne_loc {v : Place k} {g : X.G} (h : 1 < nv v (trd g.val)) : pure g.val ≠ 0 :=
  pure_ne_of_trd g fun e => sq_ne_four h (by rw [← map_pow, e, map_ofNat])

theorem one_lt_pow_loc {v : Place k} {g : X.G} (h : 1 < nv v (trd g.val)) {n : ℕ} (hn : 0 < n) :
    1 < nv v (trd (g ^ n).val) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := one_lt_trd_pow (X.toLoc v g) (by rwa [val_toLoc, trd_loc]) n
  rwa [← map_pow, val_toLoc, trd_loc] at this

/-- The last conjugate inside `K v a`. -/
theorem exists_last {v : Place k} {s g : X.G} {a b : ℕ}
    (hb : ∀ u ∈ X.K v b, X.toLoc v s * u * (X.toLoc v s)⁻¹ ∈ X.K v a)
    (hg : X.toLoc v g ∈ X.K v a)
    {t : X.Dv v} (ht : (X.toLoc v s).val = t)
    (hu : ∃ n, ¬ Bd 1 (Idem.cj (s := t) n ((X.toLoc v g).val - 1))) :
    ∃ n, X.toLoc v (s ^ n * g * (s ^ n)⁻¹) ∈ X.K v a ∧
      X.toLoc v (s ^ n * g * (s ^ n)⁻¹) ∉ X.K v b := by
  classical
  subst ht
  let h : ℕ → X.Gv v := fun n => X.toLoc v (s ^ n * g * (s ^ n)⁻¹)
  have hex : ∃ n, h n ∉ X.K v a := by
    obtain ⟨n, hn⟩ := hu
    refine ⟨n, fun hm => hn ?_⟩
    have := hm.2.mono (pow_pi_le_one v a)
    simp only [h, map_mul, map_inv, map_pow, val_cj] at this
    exact this
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    rcases e : Nat.find hex with _ | n
    · exact absurd (by simpa [h] using hg) (e ▸ Nat.find_spec hex)
    · exact ⟨n, rfl⟩
  refine ⟨n, not_not.1 (Nat.find_min hex (m := n) (by omega)), fun hm => ?_⟩
  have := Nat.find_spec hex
  rw [hn] at this
  refine this ?_
  convert hb _ hm using 1
  simp only [h, map_mul, map_inv, pow_succ']
  group

theorem exists_conj_K {v : Place k} (s : X.Gv v) (a : ℕ) :
    ∃ b, a ≤ b ∧ ∀ u ∈ X.K v b, s * u * s⁻¹ ∈ X.K v a := by
  obtain ⟨b, hb⟩ := K_conj v s⁻¹ a
  exact ⟨max a b, le_max_left _ _, fun u hu => by
    simpa using hb u (K_anti v (le_max_right _ _) hu)⟩

theorem conj_mem_K {v : Place k} {n : ℕ} {c x : X.Gv v} (hc : c ∈ X.K v 0)
    (hx : x ∈ X.K v n) : c * x * c⁻¹ ∈ X.K v n := by
  refine mem_cong_of_le (pow_pi_le_one v n) ?_
  have e : (c * x * c⁻¹).val - 1 = c.val * (x.val - 1) * (c⁻¹).val := by
    rw [mul_sub, sub_mul, mul_one, ← SL1.val_mul, ← SL1.val_mul, ← SL1.val_mul,
      mul_inv_cancel, SL1.val_one]
  rw [e]
  simpa using bd_mul (X.ia _) (X.ib _) (bd_mul (X.ia _) (X.ib _) hc.1 hx.2) (inv_mem hc).1

theorem conj_mem_R {v : {v // v ∉ S}} {W : Finset {v // v ∉ S}} {n : ℕ} {c x : X.G}
    (hc : ∀ w : {v // v ∉ S}, w ≠ v → X.toLoc w.1 c ∈ X.K w.1 0)
    (hx : x ∈ Sys.R (X.sys S) v W n) : c * x * c⁻¹ ∈ Sys.R (X.sys S) v W n := fun w hw => by
  obtain ⟨h0, h1⟩ := hx w hw
  change X.toLoc w.1 (c * x * c⁻¹) ∈ X.K w.1 0 ∧ (_ → X.toLoc w.1 (c * x * c⁻¹) ∈ X.K w.1 n)
  rw [map_mul, map_mul, map_inv]
  exact ⟨conj_mem_K (hc w hw) h0, fun hm => conj_mem_K (hc w hw) (h1 hm)⟩

/-- A deep element of `K v 1` is central only if it is `1`. -/
theorem not_central {v : Place k} (e : X.Dv v ≃ₐ[Kv v] KernelCore.Algebra.M2 (Kv v))
    {g : X.Gv v} (hg : g ∈ X.K v 1) (h1 : g ≠ 1) :
    KernelCore.Algebra.slEquiv e g ∉ Subgroup.center _ := fun hc => h1 (by
  obtain ⟨r, hr, hre⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
  have hval : g.val = sc r := e.injective (by
    rw [← KernelCore.Algebra.slEquiv_apply, ← hre, KernelCore.Algebra.sc_eq, AlgEquiv.commutes]; rfl)
  rw [Fintype.card_fin, sq_eq_one_iff] at hr
  rcases hr with rfl | rfl
  · exact SL1.ext hval
  · exfalso
    have := bd_re hg.2
    rw [hval, pow_one, show (sc (-1) - 1 : X.Dv v).re = -2 by simp; norm_num, norm_neg] at this
    rw [nv_two] at this
    exact (norm_pi_lt v).not_ge this)

/-- At every split place outside `S`, the factor of the closure is the whole group. -/
theorem N_eq_top {w : Place k} (hw : w ∈ S) (hws : Splits (emb w X.a) (emb w X.b))
    (v : {v // v ∉ S}) (hv : Splits (emb v.1 X.a) (emb v.1 X.b)) : Sys.N (X.sys S) v = ⊤ := by
  classical
  obtain ⟨u, hu, hut, -⟩ := exists_hyp hws 0
  obtain ⟨s, hs, hst, hsu⟩ := exists_hyp hv u.val
  have hsu := hsu (pure_ne_loc hut)
  obtain ⟨b₁, hb₁, hc₁⟩ := exists_conj_K (X.toLoc v.1 s) 1
  obtain ⟨b₂, -, hc₂⟩ := exists_conj_K (X.toLoc v.1 s⁻¹) 1
  set b := max b₁ b₂
  obtain ⟨g, hgN, hga, hgb⟩ := Sys.exists_mem_N_annulus (X := X.sys S) (v := v) (b := b)
    (fun v n => K_cover v.1 n) (lim_sys v) (le_max_of_le_left hb₁) fun W n => by
      choose M hM hMv using fun w : Place k => exists_pow_mem_K (X := X) w (max n 1)
      set V := insert v.1 (W.map (Function.Embedding.subtype _))
      set M₀ := ∏ w ∈ V, M w
      have hM₀ : 0 < M₀ := Finset.prod_pos fun w _ => hM w
      have hne : ∀ w' : {v // v ∉ S}, w'.1 ≠ w := fun w' e => w'.2 (e ▸ hw)
      have hd : ∀ w' : {v // v ∉ S}, w'.1 ∈ V → X.toLoc w'.1 (u ^ M₀) ∈ X.K w'.1 (max n 1) :=
        fun w' hm => by
          obtain ⟨e, he⟩ : M w'.1 ∣ M₀ := Finset.dvd_prod_of_mem M hm
          rw [he, pow_mul, map_pow, map_pow]
          exact pow_mem (hMv w'.1 _ (toLoc_mem_K_zero.2 (hu w'.1 (hne w')))) e
      have hgR : u ^ M₀ ∈ Sys.R (X.sys S) v W n := fun w' _ =>
        ⟨by change X.toLoc w'.1 _ ∈ X.K w'.1 0
            rw [map_pow]; exact pow_mem (toLoc_mem_K_zero.2 (hu w'.1 (hne w'))) _,
          fun hm => K_anti _ (le_max_left _ _) (hd w' (Finset.mem_insert_of_mem
            (Finset.mem_map_of_mem _ hm)))⟩
      have hga : X.toLoc v.1 (u ^ M₀) ∈ X.K v.1 1 :=
        K_anti _ (le_max_right _ _) (hd v (Finset.mem_insert_self _ _))
      have hnc : ¬ Commute (X.toLoc v.1 s).val ((X.toLoc v.1 (u ^ M₀)).val - 1) := fun hc => by
        have hc' := hc.add_right (Commute.one_right _)
        rw [sub_add_cancel] at hc'
        refine not_comm_pow (val_pow u M₀ ▸ pure_ne_loc (one_lt_pow_loc hut hM₀)) hsu ?_
        rw [← val_pow]
        exact loc_injective v.1 (by rw [map_mul, map_mul]; exact hc'.eq)
      have hsK : ∀ w' : {v // v ∉ S}, w' ≠ v → X.toLoc w'.1 s ∈ X.K w'.1 0 := fun w' h =>
        toLoc_mem_K_zero.2 (hs w'.1 fun e => h (Subtype.ext e))
      rcases exists_unbounded (X.toLoc v.1 s).norm_eq (by rwa [val_toLoc, trd_loc]) hnc
        with h | h
      · obtain ⟨m, h1, h2⟩ := exists_last (b := b)
          (fun x hx => hc₁ x (K_anti _ (le_max_left _ _) hx)) hga rfl (h 1)
        exact ⟨_, conj_mem_R (fun w' h => by rw [map_pow]; exact pow_mem (hsK w' h) m) hgR,
          h1, h2⟩
      · obtain ⟨m, h1, h2⟩ := exists_last (s := s⁻¹) (b := b)
          (fun x hx => hc₂ x (K_anti _ (le_max_right _ _) hx)) hga (t := star (X.toLoc v.1 s).val)
            (by rw [map_inv]; rfl) (h 1)
        exact ⟨_, conj_mem_R (fun w' h => by
          rw [map_pow, map_inv]; exact pow_mem (inv_mem (hsK w' h)) m) hgR, h1, h2⟩
  obtain ⟨e⟩ := (KernelCore.Algebra.splits_iff_equiv ((map_ne_zero _).2 X.a_ne)
    ((map_ne_zero _).2 X.b_ne)).1 hv
  let φ := KernelCore.Algebra.slEquiv e
  let N : Subgroup (X.Gv v.1) := Sys.N (X.sys S) v
  have hN : N.Normal := Sys.normal_N (weak_sys (X := X) S) v
  have : (N.map φ.toMonoidHom).Normal := Subgroup.Normal.map hN _ φ.surjective
  have : Infinite k := .of_injective _ (OInt.coe_injective (k := k))
  have : Infinite (Kv v.1) := .of_injective _ (algebraMap k (Kv v.1)).injective
  have htop := eq_top_of_normal (N.map φ.toMonoidHom) ⟨g, hgN, rfl⟩
    (not_central e hga fun e1 => hgb (e1 ▸ one_mem _))
  change N = ⊤
  rw [← Subgroup.comap_map_eq_self_of_injective (f := φ.toMonoidHom) φ.injective N, htop,
    Subgroup.comap_top]

/-- **Strong approximation** for the standard order. -/
theorem strong {w : Place k} (hw : w ∈ S) (hws : Splits (emb w X.a) (emb w X.b)) :
    (X.sys S).Strong :=
  Sys.strong_of_N (weak_sys S) (outOf S (KernelCore.Algebra.ramSet X.a_ne X.b_ne)) fun v hv =>
    N_eq_top hw hws v (not_not.1 fun hr => hv (mem_outOf.2 (KernelCore.Algebra.mem_ramSet.2 hr)))

end Ctx

/-- **Strong approximation.** -/
theorem approx : KernelCore.Contract.Approx := fun Z hZ _ => by
  obtain ⟨n, X, ⟨hn, hi⟩, ha, hb⟩ := exists_ctx Z.toAlg
  obtain ⟨w, hw⟩ : Z.S.Nonempty := Finset.card_pos.1 (by rw [hZ.2.1]; omega)
  have hs : Splits (emb w Z.a) (emb w Z.b) :=
    not_not.1 (mt (KernelCore.Algebra.ram_iff Z.toAlg w).2 (hZ.2.2 w hw))
  exact approx_of_strong Z hn hi ha hb
    (Ctx.strong hw (splits_scale (map_scale _ ha) (map_scale _ hb) hs))

end StrongApproximation

end
