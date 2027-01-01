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

public import QuaternionKernel.Criterion.Geom
public import QuaternionKernel.Iface.Walk

/-!
# Assembly of the walk on `X = HArch × Tr₀`

The geometry fixes the range `reach` needed for minorization and the window width
`2ρ + 1`. The kernel is then chosen for these, and `μ_T(g) = K_T(o, g o)`.
-/

@[expose] public section

namespace QuaternionKernel.Criterion

open MeasureTheory Finset QuaternionKernel.Hyperbolic

noncomputable section

variable {Z : Setup} (Tr : TreeSys Z)

theorem tot_self' (x : Tr.V) : Tr.tot x x = 0 := by simp [TreeSys.tot, Tr.d_self]

theorem tot_comm' (x y : Tr.V) : Tr.tot x y = Tr.tot y x := sum_congr rfl fun i _ => Tr.d_comm i x y

theorem tot_tri' (x y z : Tr.V) : Tr.tot x z ≤ Tr.tot x y + Tr.tot y z := by
  rw [TreeSys.tot, TreeSys.tot, TreeSys.tot, ← sum_add_distrib]
  exact sum_le_sum fun i _ => Tr.d_tri i x y z

theorem pres_X (g : Z.Gamma) : MeasurePreserving (fun x : Tr.X => g • x) Tr.ν Tr.ν := by
  refine (HInf.measurePreserving_smul' (toGArch Z.toAlg g)).prod
    (g := fun v : Tr.V => g • v) ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, Measure.count_apply hs,
    Measure.count_apply .of_discrete]
  exact congrArg _ (Set.encard_preimage_of_bijective (MulAction.bijective g) s)

theorem box_sub_ball {r : ℝ} (hr : 0 ≤ r) :
    (HInf.box (hO Z.toAlg) fun _ => r) ×ˢ {Tr.o} ⊆ {x : Tr.X | Tr.dst Tr.base x ≤ r} := by
  rintro ⟨a, v⟩ ⟨ha, hv⟩
  obtain rfl : v = Tr.o := hv
  change dist (hO Z.toAlg) a + Tr.tot Tr.o Tr.o ≤ r
  rw [tot_self', Nat.cast_zero, add_zero, dist_comm, HInf.dist_eq_le_iff hr]
  exact HInf.mem_box.1 ha

theorem ball_sub_box (r : ℝ) :
    {x : Tr.X | Tr.dst Tr.base x ≤ r} ⊆
      (HInf.box (hO Z.toAlg) fun _ => r) ×ˢ (Tr.ball ⌈r⌉₊ Tr.o : Set Tr.V) := by
  rintro ⟨a, v⟩ (h : dist (hO Z.toAlg) a + Tr.tot Tr.o v ≤ r)
  have h0 : (0 : ℝ) ≤ Tr.tot Tr.o v := Nat.cast_nonneg _
  refine ⟨HInf.mem_box.2 fun w => ?_, (Tr.mem_ball _ _ _).2 fun i => ?_⟩
  · rw [HInf.d, dist_comm]
    linarith [dist_le_pi_dist (hO Z.toAlg) a w]
  · have h1 : Tr.d i Tr.o v ≤ Tr.tot Tr.o v :=
      single_le_sum (f := fun i => Tr.d i Tr.o v) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have h2 : Tr.tot Tr.o v ≤ ⌈r⌉₊ := by
      exact_mod_cast (show (Tr.tot Tr.o v : ℝ) ≤ ⌈r⌉₊ by
        linarith [dist_nonneg (x := hO Z.toAlg) (y := a), Nat.le_ceil r])
    change Tr.d i Tr.o v ≤ _
    omega

/-- The geometry of `X`. -/
abbrev geomX (L : LatApi Tr) {r : ℝ} (hr : 0 < r)
    (hc : ∀ x : Tr.X, ∃ g : Z.Gamma, Tr.dst (g • Tr.base) x ≤ r) : Geom Z.Gamma Tr.X where
  ν := Tr.ν
  sfinite := by unfold TreeSys.ν; infer_instance
  smul_meas g := (pres_X Tr g).measurable
  smul_pres := pres_X Tr
  d := Tr.dst
  d_self x := by simp [TreeSys.dst, tot_self']
  d_comm x y := by rw [TreeSys.dst, TreeSys.dst, dist_comm, tot_comm']
  d_tri x y z := by
    unfold TreeSys.dst
    have : (Tr.tot x.2 z.2 : ℝ) ≤ Tr.tot x.2 y.2 + Tr.tot y.2 z.2 := by
      exact_mod_cast tot_tri' Tr x.2 y.2 z.2
    linarith [dist_triangle x.1 y.1 z.1]
  d_smul g x y := by
    change dist ((g : Z.G) • x.1) ((g : Z.G) • y.1) + Tr.tot (g • x.2) (g • y.2) = _
    simp only [TreeSys.dst, TreeSys.tot, dist_smul_hArch, Tr.d_smul]
  o := Tr.base
  proper := L.proper
  ρ := r
  cover := hc
  ball_meas := measurableSet_le ((measurable_const.dist measurable_fst).add
    ((measurable_of_countable fun v : Tr.V => (Tr.tot Tr.o v : ℝ)).comp measurable_snd))
    measurable_const
  ball_pos := by
    refine lt_of_lt_of_le ?_ (measure_mono (box_sub_ball Tr hr.le))
    rw [TreeSys.ν, Measure.prod_prod]
    exact ENNReal.mul_pos (HInf.vol_box_pos _ fun _ => hr).ne' (by simp)
  ball_fin := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (ball_sub_box Tr r))
    rw [TreeSys.ν, Measure.prod_prod]
    exact ENNReal.mul_ne_top (HInf.vol_box_ne_top _ _)
      (Measure.count_apply_lt_top.2 (Tr.ball _ _).finite_toSet).ne

variable {Tr} {L : LatApi Tr} {r reach wid : ℝ} {hr : 0 < r}
  {hcv : ∀ x : Tr.X, ∃ g : Z.Gamma, Tr.dst (g • Tr.base) x ≤ r}

/-- One step of the kernel. -/
abbrev kernX (Q : KernSys Tr reach wid) : Kern (geomX Tr L hr hcv) where
  k := Q.P 0
  meas := Q.meas
  nonneg := Q.nonneg 0
  symm := Q.symm 0
  smul := Q.smul 0
  int x := Q.int x
  sum x := Q.sum x
  C := Q.bdd.choose
  bdd := Q.bdd.choose_spec
  R := Q.range.choose
  range x y h := Q.range.choose_spec x y h

theorem iter_kernX (Q : KernSys Tr reach wid) (n : ℕ) :
    (kernX (L := L) (hr := hr) (hcv := hcv) Q).iter n = Q.P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Kern.iter, ih]
    funext x z
    rw [Q.succ]

variable (Tr) in
/-- **Assembly of the walk and Lemma 13.** -/
theorem nonempty_walkSys (L : LatApi Tr) (hK : KernFor Tr) : Nonempty (WalkSys Z) := by
  obtain ⟨C, hC0, hC⟩ := L.cover
  obtain ⟨F, h1, hF⟩ := L.gens
  obtain ⟨ρ, hρ, hdense⟩ := L.dense
  have hr : 0 < C + 1 := by linarith
  have hcv : ∀ x : Tr.X, ∃ g : Z.Gamma, Tr.dst (g • Tr.base) x ≤ C + 1 := fun x =>
    (hC x).imp fun _ h => h.trans (by linarith)
  obtain ⟨Q⟩ := hK ((geomX Tr L hr hcv).reach F) (2 * ρ + 1) (by positivity)
  obtain ⟨c, hc, hlow⟩ := Q.minor
  have hdec : Decay fun T (g : Z.Gamma) => Q.P (T + 1) Tr.base (g • Tr.base) :=
    (kernX (L := L) (hr := hr) (hcv := hcv) Q).decay_of_symm F h1 hF hc hlow Tr.base
      (K := fun T => Q.P (T + 1)) (fun T x y => by rw [iter_kernX]) fun T => Q.symm (T + 1)
  exact ⟨{
    toWalkClock := Q.toWalkClock
    μ := fun T g => Q.P (T + 1) Tr.base (g • Tr.base)
    weights := hdec.1
    decay := hdec
    Tr := Tr
    K := fun T => Q.P (T + 1)
    K_nonneg := fun T => Q.nonneg (T + 1)
    K_smul := fun T => Q.smul (T + 1)
    μ_eq := fun _ _ => rfl
    ρ := ρ
    ρ_nonneg := hρ
    dense := fun x => (hdense x).imp fun _ h => ⟨h.1, (HInf.dist_eq_le_iff hρ).1 h.2⟩
    c₃ := Q.c₃
    c₃_pos := Q.c₃_pos
    lower := fun T hT j x g hx hj hw => Q.lower T hT j x (g • x) (by
      change ∀ i, Tr.d i x.2 (g • x.2) = 2 * j i
      rwa [hx]) fun w => ⟨(hw w).1, by linarith [(hw w).2]⟩ }⟩

end

end QuaternionKernel.Criterion
