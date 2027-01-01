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

public import OddDegreeKernel.AbelianLayers.Pure
public import OddDegreeKernel.AbelianLayers.Extra
import all OddDegreeKernel.AbelianLayers.Extra

/-! # The rank bound from eigenfunctionals of the unipotent group -/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.all false

namespace LayerPart.AB

noncomputable section

open OddDegreeKernel Inputs NA Module Finset

variable {Z : Setup} {v : Place}

/-! ## Arithmetic -/

theorem exists_mul_eq_pp {n : ℕ} {c : Kv v} (hc : c ∈ Ov v) (hc' : ¬ Dp v (n + 1) c) :
    ∃ y ∈ Ov v, c * y = pp v n := by
  induction n generalizing c with
  | zero => exact ⟨c⁻¹, inv_mem_of_not_dp hc hc', by simp [mul_inv_cancel₀ (ne_zero_of_not_dp hc')]⟩
  | succ n ih =>
    by_cases h1 : Dp v 1 c
    · obtain ⟨c', hc0, rfl⟩ := Dp.iff.1 h1
      obtain ⟨y, hy, e⟩ := ih hc0 fun h => hc' (by rw [add_comm]; exact Dp.pp_mul.2 h)
      exact ⟨y, hy, by rw [mul_assoc, e, add_comm n, pp_add]⟩
    · exact ⟨c⁻¹ * pp v (n + 1), mul_mem (inv_mem_of_not_dp hc h1) (pp_mem _),
        mul_inv_cancel_left₀ (ne_zero_of_not_dp h1) _⟩

theorem dp_p_mul {n : ℕ} {c : Kv v} (hc : Dp v n c) : Dp v (n + 1) ((v.prime : Kv v) * c) := by
  rw [add_comm]; exact dp_prime.mul hc

theorem dp2_nsmul {n : ℕ} {x : Vc Z v} (hx : Dp2 n x) (i : ℕ) : Dp2 n (i • x) := by
  rw [← Nat.cast_smul_eq_nsmul (Kv v)]
  exact fun j => (hx j).mul_left (natCast_mem _ _)

theorem dp2_p_nsmul {n : ℕ} {x : Vc Z v} (hx : Dp2 n x) : Dp2 (n + 1) (v.prime • x) := by
  rw [← Nat.cast_smul_eq_nsmul (Kv v)]
  exact fun j => dp_p_mul (hx j)

variable (v) in
/-- The deep generator on the axis `i`. -/
def ax (i : Ix Z) (n : ℕ) : Vc Z v := Pi.single i (pp v n)

theorem ax_mem (i : Ix Z) (n : ℕ) : Dp2 n (ax v i n) := dp2_single i (Dp.self n)

theorem ax_mem0 (i : Ix Z) (n : ℕ) : Dp2 0 (ax v i n) := (ax_mem i n).mono (Nat.zero_le _)

theorem ax_smul (i : Ix Z) (m n : ℕ) : pp v m • ax v i n = ax v i (m + n) := by
  rw [ax, ax, ← Pi.single_smul, smul_eq_mul, pp_add]

theorem nsmul_ax (i : Ix Z) (n k : ℕ) : k • ax v i n = Pi.single i ((k : Kv v) * pp v n) := by
  rw [ax, ← Pi.single_smul, nsmul_eq_mul]

/-- Scaling a deep generator by an integral element gives a multiple. -/
theorem exists_nsmul_ax' {n : ℕ} {c : Vc Z v} (hc : Dp2 0 c) (i : Ix Z) :
    ∃ k : ℕ, Dp2 (n + 1) (sc c (ax v i n) - k • ax v i n) := by
  obtain ⟨k, hk⟩ := exists_nat_near (hc i).mem 1
  refine ⟨k, ?_⟩
  rw [nsmul_ax, ax, sc_single, ← Pi.single_sub]
  refine dp2_single i ?_
  convert (Dp.self (v := v) n).mul hk using 1
  ring

/-! ## Actions -/

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- An action of `(ℤ_v / p^N)^2` on the subspace `Zs`. -/
structure Acts (Zs : Submodule F V) (T : Vc Z v → End F V) (N : ℕ) : Prop where
  mem : ∀ x, Dp2 0 x → ∀ z ∈ Zs, T x z ∈ Zs
  add : ∀ x y z, T (x + y) z = T x (T y z)
  fix : ∀ x, Dp2 N x → ∀ z ∈ Zs, T x z = z

/-- `S` preserves `Zs` and twists the action by `c`. -/
structure Twists (Zs : Submodule F V) (T : Vc Z v → End F V) (S : End F V)
    (c : Vc Z v) : Prop where
  mem : ∀ z ∈ Zs, S z ∈ Zs
  twist : ∀ x z, S (T x z) = T (sc c x) (S z)

variable {Zs : Submodule F V} {T : Vc Z v → End F V} {N n : ℕ}

theorem Acts.congr (h : Acts Zs T N) {x y : Vc Z v} (hxy : Dp2 N (x - y)) {z : V}
    (hz : z ∈ Zs) : T x z = T y z := by
  rw [← add_sub_cancel y x, h.add, h.fix _ hxy z hz]

theorem Acts.zero (h : Acts Zs T N) {z : V} (hz : z ∈ Zs) : T 0 z = z := h.fix 0 (dp2_zero N) z hz

theorem Acts.pow (h : Acts Zs T N) (x : Vc Z v) (i : ℕ) {z : V} (hz : z ∈ Zs) :
    (T x ^ i) z = T (i • x) z := by
  induction i with
  | zero => simp [h.zero hz]
  | succ i ih => rw [pow_succ', End.mul_apply, ih, succ_nsmul', h.add]

theorem Acts.pow_p (h : Acts Zs T (n + 1)) {x : Vc Z v} (hx : Dp2 n x) {z : V}
    (hz : z ∈ Zs) : (T x ^ v.prime) z = z := by
  rw [h.pow x _ hz]; exact h.fix _ (dp2_p_nsmul hx) z hz

theorem Acts.comm (h : Acts Zs T N) (x y : Vc Z v) (z : V) : T x (T y z) = T y (T x z) := by
  rw [← h.add, ← h.add, add_comm]

variable (T) in
/-- The image of `T x - 1` on `Zs`. -/
abbrev disp (Zs : Submodule F V) (x : Vc Z v) : Submodule F V := Zs.map (T x - 1)

theorem Acts.nrm_of_disp (h : Acts Zs T (n + 1)) {x : Vc Z v} (hx : Dp2 n x) {z : V}
    (hz : z ∈ disp T Zs x) : nrm (T x) v.prime z = 0 :=
  nrm_of_mem_map (fun _ hw => h.pow_p hx hw) hz

theorem Acts.disp_of_nrm (h : Acts Zs T N) (hp : (v.prime : F) ≠ 0) {x : Vc Z v}
    (hx : Dp2 0 x) {z : V} (hz : z ∈ Zs) (hn : nrm (T x) v.prime z = 0) : z ∈ disp T Zs x :=
  mem_map_of_nrm (h.mem x hx) hz hn hp

theorem disp_le {x : Vc Z v} (h : Acts Zs T N) (hx : Dp2 0 x) : disp T Zs x ≤ Zs := by
  rintro _ ⟨w, hw, rfl⟩; exact sub_mem (h.mem x hx w hw) hw

/-- Twisting preserves displacements along `x` when `sc c x` is a multiple of `x`. -/
theorem Acts.disp_twist (h : Acts Zs T N) {x : Vc Z v} (hx : Dp2 0 x) {S : End F V}
    {c : Vc Z v} (hS : Twists Zs T S c) (hk : ∃ k : ℕ, Dp2 N (sc c x - k • x)) {z : V}
    (hz : z ∈ disp T Zs x) : S z ∈ disp T Zs x := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨w, hw, rfl⟩ := hz
  change S (T x w - w) ∈ _
  rw [map_sub, hS.twist, h.congr hk (hS.mem w hw), ← h.pow x k (hS.mem w hw)]
  exact pow_sub_mem_map (h.mem x hx) (hS.mem w hw) k

/-- An operator commuting with `T x` preserves displacements. -/
theorem disp_comm {x : Vc Z v} {S : End F V} (hS : ∀ z ∈ Zs, S z ∈ Zs)
    (hc : ∀ z, S (T x z) = T x (S z)) {z : V} (hz : z ∈ disp T Zs x) : S z ∈ disp T Zs x := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨S w, hS w hw, by change T x (S w) - S w = S (T x w - w); rw [map_sub, hc]⟩

/-! ## Eigenfunctionals -/

variable {L : Type*} [Field L] [_root_.Algebra F L]

/-- The integral pairs. -/
def Int2 (Z : Setup) (v : Place) : Set (Vc Z v) := {x | Dp2 0 x}

section Eig

variable {φ : V →ₗ[F] L} {ζ : Vc Z v → L} {z₀ : V}

theorem eig_add (h : Acts Zs T N) (he : IsEig Zs (Int2 Z v) T φ ζ) (hz : z₀ ∈ Zs) (hφ : φ z₀ ≠ 0)
    {x y : Vc Z v} (hx : Dp2 0 x) (hy : Dp2 0 y) : ζ (x + y) = ζ x * ζ y := by
  have := he (x + y) (hx.add hy) z₀ hz
  rw [h.add, he x hx _ (h.mem y hy z₀ hz), he y hy z₀ hz, ← mul_assoc] at this
  exact mul_right_cancel₀ hφ this.symm

theorem eig_fix (h : Acts Zs T N) (he : IsEig Zs (Int2 Z v) T φ ζ) (hz : z₀ ∈ Zs) (hφ : φ z₀ ≠ 0)
    {x : Vc Z v} (hx : Dp2 N x) : ζ x = 1 := by
  have := he x (hx.mono (Nat.zero_le _)) z₀ hz
  rw [h.fix x hx z₀ hz] at this
  exact (mul_eq_right₀ hφ).1 this.symm

theorem eig_ne_zero (h : Acts Zs T N) (he : IsEig Zs (Int2 Z v) T φ ζ) (hz : z₀ ∈ Zs)
    (hφ : φ z₀ ≠ 0) {x : Vc Z v} (hx : Dp2 0 x) : ζ x ≠ 0 := by
  have := eig_add h he hz hφ hx (dp2_neg hx)
  rw [add_neg_cancel, eig_fix h he hz hφ (dp2_zero N)] at this
  exact left_ne_zero_of_mul (this ▸ one_ne_zero)

theorem eig_congr (h : Acts Zs T N) (he : IsEig Zs (Int2 Z v) T φ ζ) (hz : z₀ ∈ Zs)
    (hφ : φ z₀ ≠ 0) {x y : Vc Z v} (hy : Dp2 0 y) (hxy : Dp2 N (x - y)) : ζ x = ζ y := by
  rw [← add_sub_cancel y x, eig_add h he hz hφ hy (hxy.mono (Nat.zero_le _)),
    eig_fix h he hz hφ hxy, mul_one]

theorem eig_ne_one (h : Acts Zs T (n + 1)) (hp : (v.prime : L) ≠ 0)
    (he : IsEig Zs (Int2 Z v) T φ ζ) (hz : z₀ ∈ Zs) (hφ : φ z₀ ≠ 0) {x : Vc Z v}
    (hx : Dp2 n x) (hn : nrm (T x) v.prime z₀ = 0) : ζ x ≠ 1 := fun h1 => by
  have hx0 : Dp2 0 x := hx.mono (Nat.zero_le _)
  have hit : ∀ i, φ ((T x ^ i) z₀) = φ z₀ := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', End.mul_apply, h.pow x i hz,
        he x hx0 _ (h.mem _ (dp2_nsmul hx0 i) _ hz), h1, one_mul, ← h.pow x i hz, ih]
  have := congrArg φ hn
  rw [nrm_apply, map_sum, sum_congr rfl fun i _ => hit i, sum_const, card_range, nsmul_eq_mul,
    map_zero] at this
  exact mul_ne_zero hp hφ this

/-- Distinct twists give distinct characters. -/
theorem eig_dist (h : Acts Zs T (n + 1)) (he : IsEig Zs (Int2 Z v) T φ ζ) (hz : z₀ ∈ Zs)
    (hφ : φ z₀ ≠ 0) (h1 : ∀ i, ζ (ax v i n) ≠ 1) {c c' : Vc Z v}
    (hc : Dp2 0 c) (hc' : Dp2 0 c') (hcc : ¬ Dp2 (n + 1) (c - c')) :
    ∃ x, Dp2 0 x ∧ ζ (sc c x) ≠ ζ (sc c' x) := by
  obtain ⟨x, hx, hζ⟩ : ∃ x, Dp2 0 x ∧ ζ (sc (c - c') x) ≠ 1 := by
    obtain ⟨i, hd⟩ := not_forall.1 hcc
    obtain ⟨y, hy, e⟩ := exists_mul_eq_pp ((hc.sub hc') i).mem hd
    refine ⟨Pi.single i y, dp2_single i (Dp.zero_iff.2 hy), ?_⟩
    rw [sc_single, e]; exact h1 i
  refine ⟨x, hx, fun e => hζ ?_⟩
  have := eig_add h he hz hφ (sc_mem (hc.sub hc') hx) (sc_mem hc' hx)
  rw [show sc (c - c') x + sc c' x = sc c x by
    rw [sc_comm _ x, sc_comm c' x, sc_comm c x, ← sc_add, sub_add_cancel], e] at this
  exact (mul_eq_right₀ (eig_ne_zero h he hz hφ (sc_mem hc' hx))).1 this.symm

end Eig

theorem exists_cover2 (N : ℕ) : ∃ s : Finset (Vc Z v), (∀ r ∈ s, Dp2 0 r) ∧
    ∀ x, Dp2 0 x → ∃ r ∈ s, Dp2 N (x - r) := by
  classical
  have key : ∀ a : Kv v, a ∈ Ov v → Dp v N (a - ((red v N a).val : Kv v)) := fun a ha =>
    (red_eq_iff ha (natCast_mem _ _)).1 (red_val _).symm
  refine ⟨univ.image fun (q : Ix Z → ZMod (v.prime ^ N)) (i : Ix Z) => ((q i).val : Kv v),
    fun r hr => ?_, fun x hx =>
    ⟨_, mem_image_of_mem _ (mem_univ fun i => red v N (x i)), fun i => key _ (hx i).mem⟩⟩
  obtain ⟨q, -, rfl⟩ := mem_image.1 hr
  exact fun _ => Dp.zero_iff.2 (natCast_mem _ _)

/-- The eigenspace of `ζ` among functionals on `Zs`. -/
def eigSp (h : Acts Zs T N) (ζ : Vc Z v → L) : Submodule L (Zs →ₗ[F] L) where
  carrier := {ψ | ∀ x (hx : Dp2 0 x) (z : Zs), ψ ⟨T x z, h.mem x hx z z.2⟩ = ζ x * ψ z}
  add_mem' ha hb x hx z := by simp [ha x hx z, hb x hx z, mul_add]
  zero_mem' _ _ _ := by simp
  smul_mem' c _ ha x hx z := by simp [ha x hx z, mul_left_comm]

theorem iSupIndep_eigSp {ι : Type*} (h : Acts Zs T N) (ζ : ι → Vc Z v → L)
    (hd : ∀ i j, i ≠ j → ∃ x, Dp2 0 x ∧ ζ i x ≠ ζ j x) :
    iSupIndep fun i => eigSp h (ζ i) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s w hw hsum i hi
  by_contra hi0
  choose φ hφ using fun i => (w i).exists_extend
  have hφ' : ∀ i (z : Zs), φ i z = w i z := fun i z => congr($(hφ i) z)
  have hne : ∀ i, w i ≠ 0 → ∃ z ∈ Zs, φ i z ≠ 0 := fun i hi => by
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 hi
    exact ⟨z, z.2, by rwa [hφ']⟩
  refine one_ne_zero (eig_indep (A := Int2 Z v) (T := T) h.mem φ ζ (s.filter fun i => w i ≠ 0)
    (fun i hi x hx z hz => ?_) (fun i hi => hne i (mem_filter.1 hi).2)
    (fun i _ j _ hij => hd i j hij) (fun _ => 1) (fun z hz => ?_) i (mem_filter.2 ⟨hi, hi0⟩))
  · rw [hφ' i ⟨z, hz⟩, hφ' i ⟨_, h.mem x hx z hz⟩]
    exact hw i (mem_filter.1 hi).1 x hx ⟨z, hz⟩
  · have := congr($hsum ⟨z, hz⟩)
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at this
    rw [← this]
    simp only [one_mul, hφ' _ ⟨z, hz⟩]
    exact sum_filter_of_ne fun i _ hne' e => hne' (by rw [e]; rfl)

/-! ## The rank bound -/

/-- A lift of an element of `RG`. -/
def liftR {N : ℕ} (g : RG Z v N) : Tor Z v := g.2.choose

theorem rr_liftR {N : ℕ} (g : RG Z v N) : Tor.rr v N (liftR g) = g := g.2.choose_spec

theorem dp2_r_sub {t t' : Tor Z v} (e : Tor.rr v N t = Tor.rr v N t') {x : Vc Z v}
    (hx : Dp2 0 x) : Dp2 N (sc t.r x - sc t'.r x) := by
  rw [sc_comm t.r, sc_comm t'.r, ← sc_sub]
  exact ((Tor.rr_eq_iff N t t').1 e).mul_left hx

/-- **The rank bound.** -/
theorem le_dispRank_fixed {Y : Submodule F V} [FiniteDimensional F Y] (hZ : Zs ≤ Y)
    (h : Acts Zs T (n + 1)) (hp : (v.prime : F) ≠ 0)
    (h1 : ∀ i, ∀ z ∈ Zs, nrm (T (ax v i n)) v.prime z = 0) (hne : Zs ≠ ⊥)
    (R : Tor Z v → End F V) (hR : ∀ d, Twists Zs T (R d) d.r)
    (hRs : ∀ d, ∀ z ∈ Zs, ∃ z' ∈ Zs, R d z' = z)
    {t s : End F V} {τ σ : Tor Z v} (ht : Twists Zs T t τ.r) (hs : Twists Zs T s σ.r)
    (hts : ∀ z ∈ Zs, s (t z) = t (s z)) {j : ℕ}
    (hr : orderOf (Tor.rr v (n + 1) τ) = v.prime ^ j)
    (htr : ∀ z ∈ Zs, (t ^ v.prime ^ j) z = z)
    (hσ : Tor.rr v (n + 1) σ ∉ Subgroup.zpowers (Tor.rr v (n + 1) τ)) :
    Nat.card (Cycles ((Tor.rr v (n + 1)).rangeRestrict τ)) ≤
      3 * dispRank (Y ⊓ fixedBy t) s := by
  classical
  have : FiniteDimensional F Zs := Submodule.finiteDimensional_of_le hZ
  let L := AlgebraicClosure F
  have hpL : (v.prime : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L)]; exact (_root_.map_ne_zero _).mpr hp
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff Zs).1 hne
  obtain ⟨cv, hcv, hcov⟩ := exists_cover2 (v := v) (n + 1)
  obtain ⟨i₀⟩ : Nonempty (Ix Z) := inferInstance
  have ha1 := ax_mem0 (v := v) i₀ n
  obtain ⟨φ, ζ, he, ⟨z₀, hz₀, hφ⟩, hζ1⟩ := exists_isEig (L := L) (A := Int2 Z v) (T := T) h.mem
    (fun x _ y _ z _ => h.comm x y z) cv hcv
    (fun x hx => by
      obtain ⟨r, hr, e⟩ := hcov x hx; exact ⟨r, hr, fun z hz => h.congr e hz⟩)
    ha1 hpL (fun i => T (i • ax v i₀ n)) (fun i => ⟨_, dp2_nsmul ha1 i, rfl⟩)
    (fun z hz => by rw [zero_smul, h.zero hz]) (fun z hz => h.fix _ (dp2_p_nsmul (ax_mem i₀ n)) z hz)
    (fun i z _ => by rw [succ_nsmul', h.add]) hw (ne_of_nrm (h1 i₀ w hw) hp hw0)
  have hζ2 := fun i => eig_ne_one h hpL he hz₀ hφ (ax_mem i n) (h1 i z₀ hz₀)
  let G := RG Z v (n + 1)
  have : Fintype G := Fintype.ofFinite _
  let ζg : G → Vc Z v → L := fun g x => ζ (sc (liftR g).r x)
  let E : G → Submodule L (Zs →ₗ[F] L) := fun g => eigSp h (ζg g)
  have hind : iSupIndep E := iSupIndep_eigSp h ζg fun g g' hgg =>
    eig_dist h he hz₀ hφ hζ2 (liftR g).r_mem (liftR g').r_mem fun hd => hgg (Subtype.ext (by
      rw [← rr_liftR g, ← rr_liftR g']; exact (Tor.rr_eq_iff _ _ _).2 hd))
  have hE : ∀ g, E g ≠ ⊥ := fun g => by
    refine (Submodule.ne_bot_iff _).2 ⟨pre ((R (liftR g)).restrict (hR _).mem) (φ ∘ₗ Zs.subtype),
      fun x hx z => ?_, fun h0 => ?_⟩
    · change φ (R _ (T x z)) = _ * φ (R _ z)
      rw [(hR _).twist]
      exact he _ (sc_mem (liftR g).r_mem hx) _ ((hR _).mem z z.2)
    · obtain ⟨z, hz, rfl⟩ := hRs (liftR g) z₀ hz₀
      exact hφ congr($h0 ⟨z, hz⟩)
  have hmove : ∀ {u : End F V} {d : Tor Z v} (hu : Twists Zs T u d.r) (g : G), ∀ ψ ∈ E g,
      pre (u.restrict hu.mem) ψ ∈ E ((Tor.rr v (n + 1)).rangeRestrict d * g) := by
    intro u d hu g ψ hψ x hx z
    have hx' := sc_mem d.r_mem hx
    have e1 : u.restrict hu.mem ⟨T x z, h.mem x hx z z.2⟩ =
        ⟨T (sc d.r x) (u.restrict hu.mem z), h.mem _ hx' _ (hu.mem z z.2)⟩ :=
      Subtype.ext (hu.twist x z)
    rw [pre_apply, pre_apply, e1, hψ _ hx']
    congr 1
    simp only [ζg]
    rw [sc_sc, ← Tor.r_mul]
    refine eig_congr h he hz₀ hφ (sc_mem (liftR _).r_mem hx) (dp2_r_sub ?_ hx)
    rw [map_mul, rr_liftR, rr_liftR, mul_comm]; rfl
  have hord : orderOf ((Tor.rr v (n + 1)).rangeRestrict τ) = v.prime ^ j := by
    rw [← Subgroup.orderOf_coe]; exact hr
  obtain ⟨Wd, hWd, hcard⟩ := exists_rank_sub_one hind hE (hmove ht) (hmove hs)
    (fun g ψ _ => by
      rw [hord, pre_pow]
      refine LinearMap.ext fun z => congrArg ψ (Subtype.ext ?_)
      rw [Module.End.pow_restrict]
      exact htr z z.2)
    (fun ⟨k, hk⟩ => hσ ⟨k, congrArg Subtype.val hk⟩)
  refine hcard.trans (Nat.mul_le_mul_left _ (finrank_le_dispRank hZ ht.mem hs.mem hts ?_ htr hWd))
  rw [Nat.cast_pow]; exact pow_ne_zero _ hp

end

end LayerPart.AB
