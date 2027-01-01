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

public import FunctionFieldKernel.Group.Sys

/-!
# Adelic systems from local orders

At each place `v` we have a group `Gv v` embedded multiplicatively in an algebra `Av v` over
an ultrametric normed field `Fv v`, and an order `O v` in that algebra. The congruence
subgroup of a level `m` with local generator `t = gen v m` consists of the `g` with
`g ∈ O v` and `g - 1 ∈ t • O v`.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

namespace KernelCore.Group

open Filter Topology Metric

/-- A local order in an algebra over an ultrametric field, with a group inside the algebra. -/
structure LocOrd (F A G : Type) [NormedField F] [Ring A] [Algebra F A] [Group G] where
  val : G →* A
  inj : Function.Injective val
  O : Subring A
  smul_mem : ∀ c : F, ‖c‖ ≤ 1 → ∀ x ∈ O, c • x ∈ O
  inv_mem' : ∀ g : G, val g ∈ O → val g⁻¹ ∈ O
  absorb : ∀ x : A, ∃ c : F, c ≠ 0 ∧ c • x ∈ O
  coord : A ≃ₗ[F] (Fin 4 → F)
  bdd : ∃ R : ℝ, ∀ x ∈ O, ‖coord x‖ ≤ R
  nbhd : ∃ r : ℝ, 0 < r ∧ ∀ x, ‖coord x‖ ≤ r → x ∈ O
  closed : IsClosed (Set.range fun g => coord (val g))
  compact : ∀ R : ℝ, IsCompact (closedBall (0 : F) R)

namespace LocOrd

variable {F A G : Type} [NormedField F] [Ring A] [Algebra F A] [Group G] (P : LocOrd F A G)

/-- `x ∈ t • O`. -/
def In (t : F) (x : A) : Prop := ∃ y ∈ P.O, x = t • y

variable {P}

theorem In.zero (t : F) : P.In t 0 := ⟨0, zero_mem _, (smul_zero _).symm⟩

theorem In.add {t : F} {x y : A} (hx : P.In t x) (hy : P.In t y) : P.In t (x + y) :=
  let ⟨a, ha, ea⟩ := hx; let ⟨b, hb, eb⟩ := hy
  ⟨a + b, add_mem ha hb, by rw [ea, eb, smul_add]⟩

theorem In.neg {t : F} {x : A} (hx : P.In t x) : P.In t (-x) :=
  let ⟨a, ha, ea⟩ := hx
  ⟨-a, neg_mem ha, by rw [ea, smul_neg]⟩

theorem In.mul_left {t : F} {x y : A} (hx : x ∈ P.O) (hy : P.In t y) : P.In t (x * y) :=
  let ⟨a, ha, ea⟩ := hy
  ⟨x * a, mul_mem hx ha, by rw [ea, mul_smul_comm]⟩

theorem In.mul_right {t : F} {x y : A} (hx : P.In t x) (hy : y ∈ P.O) : P.In t (x * y) :=
  let ⟨a, ha, ea⟩ := hx
  ⟨a * y, mul_mem ha hy, by rw [ea, smul_mul_assoc]⟩

theorem In.mono {s t : F} (ht : t ≠ 0) (h : ‖s‖ ≤ ‖t‖) {x : A} (hx : P.In s x) : P.In t x := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨(s / t) • a, P.smul_mem _ ?_ a ha, ?_⟩
  · rw [norm_div, div_le_one (norm_pos_iff.2 ht)]; exact h
  · rw [smul_smul, mul_div_cancel₀ _ ht]

theorem in_one {x : A} : P.In 1 x ↔ x ∈ P.O :=
  ⟨fun ⟨_, h, e⟩ => by rwa [e, one_smul], fun h => ⟨x, h, (one_smul _ _).symm⟩⟩

theorem In.mem {t : F} (ht : ‖t‖ ≤ 1) {x : A} (hx : P.In t x) : x ∈ P.O :=
  in_one.1 (hx.mono one_ne_zero (by rwa [norm_one]))

theorem in_iff {t : F} (ht : t ≠ 0) {x : A} : P.In t x ↔ t⁻¹ • x ∈ P.O :=
  ⟨fun ⟨_, h, e⟩ => by rwa [e, inv_smul_smul₀ ht], fun h => ⟨_, h, (smul_inv_smul₀ ht _).symm⟩⟩

theorem in_mul {s t : F} {x : A} : P.In (s * t) x ↔ ∃ y, P.In t y ∧ x = s • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, mul_smul _ _ _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (mul_smul _ _ _).symm⟩

variable (P)

/-- The congruence subgroup of local generator `t`. -/
def K (t : F) : Subgroup G where
  carrier := {g | P.val g ∈ P.O ∧ P.In t (P.val g - 1)}
  one_mem' := ⟨by rw [map_one]; exact one_mem _, by rw [map_one, sub_self]; exact In.zero t⟩
  mul_mem' {g h} hg hh := by
    refine ⟨by rw [map_mul]; exact mul_mem hg.1 hh.1, ?_⟩
    rw [map_mul, show P.val g * P.val h - 1 = P.val g * (P.val h - 1) + (P.val g - 1) by
      noncomm_ring]
    exact (hh.2.mul_left hg.1).add hg.2
  inv_mem' {g} hg := by
    refine ⟨P.inv_mem' g hg.1, ?_⟩
    have : P.val g⁻¹ - 1 = -(P.val g⁻¹ * (P.val g - 1)) := by
      rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]
    rw [this]
    exact (hg.2.mul_left (P.inv_mem' g hg.1)).neg

variable {P}

theorem mem_K {t : F} {g : G} : g ∈ P.K t ↔ P.val g ∈ P.O ∧ P.In t (P.val g - 1) := Iff.rfl

theorem mem_K_one {g : G} : g ∈ P.K 1 ↔ P.val g ∈ P.O :=
  ⟨And.left, fun h => ⟨h, in_one.2 (sub_mem h (one_mem _))⟩⟩

theorem K_mono {s t : F} (ht : t ≠ 0) (h : ‖s‖ ≤ ‖t‖) : P.K s ≤ P.K t :=
  fun _ hg => ⟨hg.1, hg.2.mono ht h⟩

theorem K_congr {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) (h : ‖s‖ = ‖t‖) : P.K s = P.K t :=
  le_antisymm (K_mono ht h.le) (K_mono hs h.ge)

theorem conj_mem_K {t : F} {k h : G} (hk : k ∈ P.K 1) (hh : h ∈ P.K t) :
    k * h * k⁻¹ ∈ P.K t := by
  have hk' := mem_K_one.1 (inv_mem hk)
  have hk := mem_K_one.1 hk
  refine ⟨mem_K_one.1 (mul_mem (mul_mem (mem_K_one.2 hk) (mem_K_one.2 hh.1))
    (mem_K_one.2 hk')), ?_⟩
  have : P.val (k * h * k⁻¹) - 1 = P.val k * (P.val h - 1) * P.val k⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  rw [this]
  exact (hh.2.mul_left hk).mul_right hk'

theorem inv_mul_mem_K {t : F} {g h : G} (hg : g ∈ P.K 1) (hh : h ∈ P.K 1) :
    g⁻¹ * h ∈ P.K t ↔ P.In t (P.val h - P.val g) := by
  have hm := mem_K_one.1 (mul_mem (inv_mem hg) hh)
  have hg' := mem_K_one.1 (inv_mem hg)
  rw [mem_K, and_iff_right hm]
  constructor
  · intro H
    have : P.val h - P.val g = P.val g * (P.val (g⁻¹ * h) - 1) := by
      rw [mul_sub, mul_one, ← map_mul, mul_inv_cancel_left]
    rw [this]; exact H.mul_left (mem_K_one.1 hg)
  · intro H
    have : P.val (g⁻¹ * h) - 1 = P.val g⁻¹ * (P.val h - P.val g) := by
      rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
    rw [this]; exact H.mul_left hg'

/-- For every `g` there is a scalar `c` with `g (c t O) g⁻¹ ⊆ t O`. -/
theorem exists_conj (g : G) : ∃ c : F, c ≠ 0 ∧ ∀ t : F, ∀ h ∈ P.K (c * t),
    g * h * g⁻¹ ∈ P.K t ∨ ¬ ‖t‖ ≤ 1 := by
  obtain ⟨c, hc, hcO⟩ := P.absorb (P.val g)
  obtain ⟨d, hd, hdO⟩ := P.absorb (P.val g⁻¹)
  refine ⟨c * d, mul_ne_zero hc hd, fun t h hh => ?_⟩
  by_cases ht : ‖t‖ ≤ 1
  swap; · exact Or.inr ht
  left
  have e : P.val (g * h * g⁻¹) - 1 = P.val g * (P.val h - 1) * P.val g⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨y, hy, ey⟩ := in_mul.1 hh.2
  have H : P.In t (P.val (g * h * g⁻¹) - 1) := by
    have := (hy.mul_left hcO).mul_right hdO
    rw [e, ey]
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm d c] using this
  exact ⟨by simpa using add_mem (H.mem ht) (one_mem P.O), H⟩

theorem norm_le_of_in {R : ℝ} (hR : ∀ x ∈ P.O, ‖P.coord x‖ ≤ R) {t : F} {x : A}
    (hx : P.In t x) : ‖P.coord x‖ ≤ ‖t‖ * R := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hR y hy) (norm_nonneg _)

theorem in_of_norm_le {r : ℝ} (hr : ∀ x, ‖P.coord x‖ ≤ r → x ∈ P.O) {t : F} (ht : t ≠ 0)
    {x : A} (hx : ‖P.coord x‖ ≤ ‖t‖ * r) : P.In t x := by
  rw [in_iff ht]
  refine hr _ ?_
  rw [map_smul, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 ht)]
  exact hx

/-- An order is closed in coordinates. -/
theorem isClosed_O : IsClosed (P.coord '' P.O) := by
  obtain ⟨r, hr0, hr⟩ := P.nbhd
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  refine fun c hc => ⟨r, hr0, fun d hd hdo => hc ?_⟩
  obtain ⟨y, hy, rfl⟩ := hdo
  have : P.coord.symm c - y ∈ P.O := hr _ (by
    rw [map_sub, P.coord.apply_symm_apply, ← dist_eq_norm, dist_comm]; exact hd.le)
  exact ⟨_, add_mem this hy, by simp⟩

end LocOrd

/-- A family of local orders with levels. -/
structure OrdSys (V L G : Type) (Fv Av Gv : V → Type) [∀ v, NormedField (Fv v)]
    [∀ v, Ring (Av v)] [∀ v, Algebra (Fv v) (Av v)] [Group G] [∀ v, Group (Gv v)] where
  P : ∀ v, LocOrd (Fv v) (Av v) (Gv v)
  gen : ∀ v, L → Fv v
  gen_ne : ∀ v m, gen v m ≠ 0
  gen_le : ∀ v m, ‖gen v m‖ ≤ 1
  one : L
  gen_one : ∀ v, ‖gen v one‖ = 1
  inter : ∀ m n, ∃ k, ∀ v, ‖gen v k‖ ≤ min ‖gen v m‖ ‖gen v n‖
  supp : L → Finset V
  supp_spec : ∀ m v, v ∉ supp m → ‖gen v m‖ = 1
  small : ∀ v (ε : ℝ), 0 < ε → ∃ m, ‖gen v m‖ ≤ ε
  loc : ∀ v, G →* Gv v
  fin : ∀ g, {v | (P v).val (loc v g) ∉ (P v).O}.Finite

namespace OrdSys

variable {V L G : Type} {Fv Av Gv : V → Type} [∀ v, NormedField (Fv v)]
    [∀ v, Ring (Av v)] [∀ v, Algebra (Fv v) (Av v)] [Group G] [∀ v, Group (Gv v)]
    (D : OrdSys V L G Fv Av Gv)

theorem K_one (v : V) : (D.P v).K (D.gen v D.one) = (D.P v).K 1 :=
  LocOrd.K_congr (D.gen_ne _ _) one_ne_zero (by rw [D.gen_one, norm_one])

theorem exists_le (v : V) {c : Fv v} (hc : c ≠ 0) : ∃ m, ‖D.gen v m‖ ≤ ‖c‖ :=
  D.small v _ (norm_pos_iff.2 hc)

/-- The adelic system attached to a family of local orders. -/
def sys : Sys V L G Gv where
  K v m := (D.P v).K (D.gen v m)
  one := D.one
  le_one v m := LocOrd.K_mono (D.gen_ne _ _) (by rw [D.gen_one]; exact D.gen_le v m)
  inter m n := let ⟨k, hk⟩ := D.inter m n
    ⟨k, fun v => le_inf (LocOrd.K_mono (D.gen_ne _ _) (le_min_iff.1 (hk v)).1)
      (LocOrd.K_mono (D.gen_ne _ _) (le_min_iff.1 (hk v)).2)⟩
  supp := D.supp
  supp_spec m v hv := LocOrd.K_congr (D.gen_ne _ _) (D.gen_ne _ _)
    (by rw [D.gen_one, D.supp_spec m v hv])
  normal v m k hk h hh := LocOrd.conj_mem_K (D.K_one v ▸ hk) hh
  conj v g m := by
    obtain ⟨c, hc, h⟩ := (D.P v).exists_conj g
    have hct := mul_ne_zero hc (D.gen_ne v m)
    obtain ⟨n, hn⟩ := D.exists_le v hct
    exact ⟨n, fun x hx => (h _ x (LocOrd.K_mono hct hn hx)).resolve_right
      (not_not.2 (D.gen_le v m))⟩
  sep v g hg := by
    obtain ⟨R, hR⟩ := (D.P v).bdd
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 (zero_mem _))
    suffices h0 : (D.P v).coord ((D.P v).val g - 1) = 0 from (D.P v).inj (by
      rw [map_one]; exact sub_eq_zero.1 ((D.P v).coord.map_eq_zero_iff.1 h0))
    by_contra hne
    have hpos := norm_pos_iff.2 hne
    obtain ⟨m, hm⟩ := D.small v (‖(D.P v).coord ((D.P v).val g - 1)‖ / (R + 1)) (by positivity)
    have h1 := LocOrd.norm_le_of_in hR (hg m).2
    rw [le_div_iff₀ (by positivity)] at hm
    have := norm_pos_iff.2 (D.gen_ne v m)
    nlinarith
  loc := D.loc
  fin g := (D.fin g).subset fun v hv h => hv (by
    rw [D.K_one]; exact LocOrd.mem_K_one.2 h)

theorem sys_K_one (v : V) : D.sys.K v D.sys.one = (D.P v).K 1 := D.K_one v

/-- Compactness of the local groups `K v`. -/
noncomputable def cpt : D.sys.Cpt where
  W v := Fin 4 → Fv v
  emb v g := (D.P v).coord ((D.P v).val g)
  C v := closedBall 0 (D.P v).bdd.choose
  compact v := by
    have := isCompact_univ_pi fun _ : Fin 4 => (D.P v).compact (D.P v).bdd.choose
    refine this.of_isClosed_subset isClosed_closedBall fun x hx i _ => ?_
    exact mem_closedBall_zero_iff.2 ((norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.1 hx))
  mem v g hg := by
    rw [D.sys_K_one] at hg
    exact mem_closedBall_zero_iff.2 ((D.P v).bdd.choose_spec _ (LocOrd.mem_K_one.1 hg))
  lift v w hw := by
    have hcl := (D.P v).closed.inter (LocOrd.isClosed_O (P := D.P v))
    obtain ⟨⟨g, rfl⟩, y, hy, e⟩ := closure_minimal (by
      rintro _ ⟨g, hg, rfl⟩
      rw [D.sys_K_one] at hg
      exact ⟨⟨g, rfl⟩, _, LocOrd.mem_K_one.1 hg, rfl⟩) hcl hw
    rw [(D.P v).coord.injective e] at hy
    refine ⟨g, ?_, rfl⟩
    rw [D.sys_K_one]; exact LocOrd.mem_K_one.2 hy
  ind v m g hg := by
    obtain ⟨r, hr0, hr⟩ := (D.P v).nbhd
    have ht := D.gen_ne v m
    refine ⟨_, closedBall_mem_nhds _ (mul_pos (norm_pos_iff.2 ht) hr0), fun h hh hd => ?_⟩
    rw [D.sys_K_one] at hg hh
    refine (LocOrd.inv_mul_mem_K hg hh).2 (LocOrd.in_of_norm_le hr ht ?_)
    rwa [map_sub, ← dist_eq_norm]

end OrdSys

end KernelCore.Group
