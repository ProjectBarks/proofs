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

public import TernaryKernel.Abelian.Rank

/-!
# The action of the half-turn on characters of the unipotent group
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.AB

open TernaryKernel Module Finset

noncomputable section

variable {v : Place} {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Zs : Submodule F V} {T : Kv v × Kv v → End F V} {N n : ℕ}
  {L : Type*} [Field L] [_root_.Algebra F L]

theorem dp2_nat (a b : ℕ) : Dp2 0 ((a : Kv v), (b : Kv v)) :=
  ⟨Dp.zero_iff.2 (natCast_mem _ _), Dp.zero_iff.2 (natCast_mem _ _)⟩

theorem dp2_one : Dp2 0 ((1, 0) : Kv v × Kv v) := ⟨Dp.zero_iff.2 (one_mem _), Dp.zero 0⟩
theorem dp2_two : Dp2 0 ((0, 1) : Kv v × Kv v) := ⟨Dp.zero 0, Dp.zero_iff.2 (one_mem _)⟩

theorem exists_nat2 {x : Kv v × Kv v} (hx : Dp2 0 x) (N : ℕ) :
    ∃ a b : ℕ, Dp2 N (x - (a • ((1, 0) : Kv v × Kv v) + b • ((0, 1) : Kv v × Kv v))) := by
  obtain ⟨a, ha⟩ := exists_nat_near hx.1.mem N
  obtain ⟨b, hb⟩ := exists_nat_near hx.2.mem N
  exact ⟨a, b, by simpa using ha, by simpa using hb⟩

section
variable {φ : V →ₗ[F] L} {ζ : Kv v × Kv v → L} {z₀ : V}
  (h : Acts Zs T (n + 1)) (he : IsEig Zs (Int2 v) T φ ζ) (hz : z₀ ∈ Zs) (hφ : φ z₀ ≠ 0)
include h he hz hφ

theorem eig_nsmul {x : Kv v × Kv v} (hx : Dp2 0 x) (i : ℕ) : ζ (i • x) = ζ x ^ i := by
  induction i with
  | zero => rw [zero_smul, pow_zero]; exact eig_fix h he hz hφ (dp2_zero _)
  | succ i ih => rw [succ_nsmul, eig_add h he hz hφ (dp2_nsmul hx i) hx, ih, pow_succ]

theorem isPrimitiveRoot_eig {x : Kv v × Kv v} (hx : Dp2 0 x) (h1 : ζ (v.prime ^ n • x) ≠ 1) :
    IsPrimitiveRoot (ζ x) (v.prime ^ (n + 1)) := by
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow ?_ ?_)
  · rwa [← eig_nsmul h he hz hφ hx]
  · rw [← eig_nsmul h he hz hφ hx]
    refine eig_fix h he hz hφ ?_
    rw [pow_succ', mul_smul]
    refine dp2_p_nsmul ?_
    rw [← Nat.cast_smul_eq_nsmul (Kv v), Nat.cast_pow]
    exact ⟨(Dp.self n).mul_right hx.1.mem, (Dp.self n).mul_right hx.2.mem⟩

/-- The value of `ζ` in terms of the two generators. -/
theorem eig_eq_pow {x : Kv v × Kv v} {a b : ℕ}
    (hab : Dp2 (n + 1) (x - (a • ((1, 0) : Kv v × Kv v) + b • ((0, 1) : Kv v × Kv v)))) :
    ζ x = ζ (1, 0) ^ a * ζ (0, 1) ^ b := by
  have e1 := dp2_nsmul (dp2_one (v := v)) a
  have e2 := dp2_nsmul (dp2_two (v := v)) b
  rw [eig_congr h he hz hφ (e1.add e2) hab, eig_add h he hz hφ e1 e2,
    eig_nsmul h he hz hφ dp2_one, eig_nsmul h he hz hφ dp2_two]

/-- The half-turn acts on the character `ζ` as the scaling by `(e, e⁻¹)`. -/
theorem exists_eig_swap (h1 : ζ (ax1 v n) ≠ 1) (h2 : ζ (ax2 v n) ≠ 1) :
    ∃ e : (ZMod (v.prime ^ (n + 1)))ˣ, ∀ x, Dp2 0 x →
      ζ (swp x) = ζ (sc (liftX (e, e⁻¹)) x) := by
  have p1 := isPrimitiveRoot_eig h he hz hφ dp2_one (x := (1, 0)) (by simpa [ax1] using h1)
  have p2 := isPrimitiveRoot_eig h he hz hφ dp2_two (x := (0, 1)) (by simpa [ax2] using h2)
  set M := v.prime ^ (n + 1) with hM
  have hM0 : 0 < M := NeZero.pos _
  obtain ⟨a, -, ha⟩ := p1.eq_pow_of_pow_eq_one p2.inv.pow_eq_one
  have hcop : a.Coprime M := (p1.pow_iff_coprime hM0 a).1 (ha ▸ p2.inv)
  let e : (ZMod M)ˣ := ZMod.unitOfCoprime a hcop
  set b := ((e⁻¹ : (ZMod M)ˣ) : ZMod M).val with hb
  have hpw : ∀ {w : L}, w ^ M = 1 → ∀ i j : ℕ, (i : ZMod M) = j → w ^ i = w ^ j := by
    intro w hw i j hij
    rw [ZMod.natCast_eq_natCast_iff] at hij
    rw [pow_eq_pow_mod i hw, pow_eq_pow_mod j hw, hij]
  have hab : ((a * b : ℕ) : ZMod M) = (1 : ℕ) := by
    rw [Nat.cast_mul, hb, ZMod.natCast_zmod_val, Nat.cast_one]; exact e.mul_inv
  have hbb : ζ (0, 1) ^ b = (ζ (1, 0))⁻¹ := by
    have : (ζ (0, 1) ^ b)⁻¹ = ζ (1, 0) := by
      rw [← inv_pow, ← ha, ← pow_mul, hpw p1.pow_eq_one _ _ hab, pow_one]
    rw [← this, inv_inv]
  refine ⟨e, fun x hx => ?_⟩
  obtain ⟨i, j, hij⟩ := exists_nat2 hx (n + 1)
  have hL : liftX (e, e⁻¹) = (((e : ZMod M).val : Kv v), (b : Kv v)) := rfl
  set a' := (e : ZMod M).val with ha'
  have hd : Dp2 0 ((a' : Kv v), (b : Kv v)) := dp2_nat _ _
  have q2 : ζ (sc (liftX (e, e⁻¹)) x) = ζ (1, 0) ^ (a * i) * ζ (0, 1) ^ (b * j) := by
    rw [hL]
    have hd2 : Dp2 (n + 1) (sc ((a' : Kv v), (b : Kv v)) x -
        ((a' * i) • ((1, 0) : Kv v × Kv v) + (b * j) • ((0, 1) : Kv v × Kv v))) := by
      have h1 := hij.mul_left hd
      have h2 : sc ((a' : Kv v), (b : Kv v)) x -
          ((a' * i) • ((1, 0) : Kv v × Kv v) + (b * j) • ((0, 1) : Kv v × Kv v)) =
          sc ((a' : Kv v), (b : Kv v)) (x - (i • ((1, 0) : Kv v × Kv v) +
            j • ((0, 1) : Kv v × Kv v))) := by
        refine Prod.ext ?_ ?_ <;> simp [sc] <;> ring
      rwa [h2]
    rw [eig_eq_pow h he hz hφ hd2, hpw p1.pow_eq_one (a' * i) (a * i) (by simp [ha', e])]
  have hx2 : Dp2 0 (x.2, x.1) := ⟨hx.2, hx.1⟩
  have hd1 : Dp2 (n + 1) ((x.2, x.1) -
      (j • ((1, 0) : Kv v × Kv v) + i • ((0, 1) : Kv v × Kv v))) :=
    ⟨by simpa using hij.2, by simpa using hij.1⟩
  have q1 : ζ (swp x) * (ζ (1, 0) ^ j * ζ (0, 1) ^ i) = 1 := by
    rw [← eig_eq_pow h he hz hφ hd1, ← eig_add h he hz hφ hx.swp hx2]
    refine eig_fix h he hz hφ ?_
    rw [show swp x + (x.2, x.1) = 0 by ext <;> simp [swp]]
    exact dp2_zero _
  rw [eq_inv_of_mul_eq_one_left q1, q2, pow_mul, pow_mul, ha, hbb, inv_pow, inv_pow, mul_inv,
    mul_comm]

end

/-- The scaling attached to `swapR e g`. -/
theorem dp2_swapR (hn : 1 ≤ N) (e : (ZMod (v.prime ^ N))ˣ) (g : RG v N) :
    Dp2 N (sc (liftX (e, e⁻¹)) ((liftR g).r.2, (liftR g).r.1) - (liftR (swapR hn e g)).r) := by
  have e1 : Tor.rr v N (liftR (swapR hn e g)) = swap e (Tor.rr v N (liftR g)) := by
    rw [rr_liftR, rr_liftR]; rfl
  have hm := (liftR g).r_mem
  have hm' := (liftR (swapR hn e g)).r_mem
  have hl := liftX_mem (v := v) (e, e⁻¹)
  have hs := sc_mem hl (x := ((liftR g).r.2, (liftR g).r.1)) ⟨hm.2, hm.1⟩
  rw [Dp2, Prod.fst_sub, Prod.snd_sub, ← red_eq_iff hs.1.mem hm'.1.mem,
    ← red_eq_iff hs.2.mem hm'.2.mem, ← Tor.rr_fst, ← Tor.rr_snd, e1]
  simp only [sc, swap, Units.val_mul, Tor.rr_fst, Tor.rr_snd]
  rw [red_mul hl.1.mem hm.2.mem, red_mul hl.2.mem hm.1.mem]
  simp only [liftX, red_val, and_self]

theorem cyc_sub {G : Type*} [CommGroup G] [Finite G] {H : Subgroup G} {a : H} {σ : H → H}
    {τ : G → G} (hσ : ∀ x : H, (σ x : G) = τ x)
    (hτ : ∀ x y : G, cyc (a : G) x = cyc (a : G) y → cyc (a : G) (τ x) = cyc (a : G) (τ y))
    (x y : H) (h : cyc a x = cyc a y) : cyc a (σ x) = cyc a (σ y) := by
  rw [← cyc_coe_iff, hσ, hσ]
  exact hτ _ _ (cyc_coe_iff.2 h)

theorem cyc_swapR {k m : ℕ} {τ σ : Tor v} (hP : GPair k m τ σ) (hn : 1 ≤ N)
    (e : (ZMod (v.prime ^ N))ˣ) (x y : RG v N)
    (h : cyc ((Tor.rr v N).rangeRestrict τ) x = cyc ((Tor.rr v N).rangeRestrict τ) y) :
    cyc ((Tor.rr v N).rangeRestrict τ) (swapR hn e x) =
      cyc ((Tor.rr v N).rangeRestrict τ) (swapR hn e y) :=
  cyc_sub (H := (Tor.rr v N).range) (a := (Tor.rr v N).rangeRestrict τ) (σ := swapR hn e)
    (τ := swap e) (fun _ => rfl) (fun _ _ h => GPair.cyc_swap (n := N) (e := e) hP h) x y h

theorem swapR_mul {k m : ℕ} {τ σ : Tor v} (hP : GPair k m τ σ) (hn : 1 ≤ N)
    (e : (ZMod (v.prime ^ N))ˣ) (x : RG v N) :
    swapR hn e ((Tor.rr v N).rangeRestrict σ * x) =
      (Tor.rr v N).rangeRestrict σ * swapR hn e x := by
  refine Subtype.ext ?_
  change swap e (Tor.rr v N σ * x) = Tor.rr v N σ * swap e x
  rw [hP.rr_s, swap_mul_torusS]

/-- **Lemma 15.** -/
theorem le_qRank_fixed {Y : Submodule F V} [FiniteDimensional F Y] (hZ : Zs ≤ Y)
    (h : Acts Zs T (n + 1)) (hp : (v.prime : F) ≠ 0)
    (h1 : ∀ z ∈ Zs, nrm (T (ax1 v n)) v.prime z = 0)
    (h2 : ∀ z ∈ Zs, nrm (T (ax2 v n)) v.prime z = 0) (hne : Zs ≠ ⊥)
    (R : Tor v → End F V) (hR : ∀ d, Twists Zs T (R d) d.r)
    (hRs : ∀ d, ∀ z ∈ Zs, ∃ z' ∈ Zs, R d z' = z)
    {t s c : End F V} {τ σ : Tor v} {k m : ℕ} (hP : GPair k m τ σ) (hk : k < n + 1)
    (hm : m ≤ n + 1) (ht : Twists Zs T t τ.r) (hs : Twists Zs T s σ.r)
    (hc : ∀ z ∈ Zs, c z ∈ Zs) (hcT : ∀ x z, c (T x z) = T (swp x) (c z))
    (hts : ∀ z ∈ Zs, s (t z) = t (s z)) (htc : ∀ z ∈ Zs, t (c (t z)) = c z)
    (htr : ∀ z ∈ Zs, (t ^ v.prime ^ (n + 1 - k)) z = z) :
    v.prime ^ (n + 1) ≤ 128 * qRank Y t s c := by
  classical
  have : FiniteDimensional F Zs := Submodule.finiteDimensional_of_le hZ
  let L := AlgebraicClosure F
  have hpL : (v.prime : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L)]; exact (_root_.map_ne_zero _).mpr hp
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff Zs).1 hne
  obtain ⟨cv, hcv, hcov⟩ := exists_cover2 (v := v) (n + 1)
  have ha1 : Dp2 0 (ax1 v n) := (ax1_mem n).mono (Nat.zero_le _)
  obtain ⟨φ, ζ, he, ⟨z₀, hz₀, hφ⟩, hζ1⟩ := exists_isEig (L := L) (A := Int2 v) (T := T) h.mem
    (fun x _ y _ z _ => h.comm x y z) cv hcv
    (fun x hx => by
      obtain ⟨r, hr, e⟩ := hcov x hx; exact ⟨r, hr, fun z hz => h.congr e hz⟩)
    ha1 hpL (fun i => T (i • ax1 v n)) (fun i => ⟨_, dp2_nsmul ha1 i, rfl⟩)
    (fun z hz => by rw [zero_smul, h.zero hz]) (fun z hz => h.fix _ (dp2_p_nsmul (ax1_mem n)) z hz)
    (fun i z _ => by rw [succ_nsmul', h.add]) hw (ne_of_nrm (h1 w hw) hp hw0)
  have hζ2 := eig_ne_one h hpL he hz₀ hφ (ax2_mem n) (h2 z₀ hz₀)
  let G := RG v (n + 1)
  have : Fintype G := Fintype.ofFinite _
  let ζg : G → Kv v × Kv v → L := fun g x => ζ (sc (liftR g).r x)
  let E : G → Submodule L (Zs →ₗ[F] L) := fun g => eigSp h (ζg g)
  have hind : iSupIndep E := iSupIndep_eigSp h ζg fun g g' hgg =>
    eig_dist h he hz₀ hφ hζ1 hζ2 (liftR g).r_mem (liftR g').r_mem fun hd => hgg (Subtype.ext (by
      rw [← rr_liftR g, ← rr_liftR g']; exact (Tor.rr_eq_iff _ _ _).2 hd))
  have hE : ∀ g, E g ≠ ⊥ := fun g => by
    refine (Submodule.ne_bot_iff _).2 ⟨pre ((R (liftR g)).restrict (hR _).mem) (φ ∘ₗ Zs.subtype),
      fun x hx z => ?_, fun h0 => ?_⟩
    · change φ (R _ (T x z)) = _ * φ (R _ z)
      rw [(hR _).twist]
      exact he _ (sc_mem (liftR g).r_mem hx) _ ((hR _).mem z z.2)
    · obtain ⟨z, hz, rfl⟩ := hRs (liftR g) z₀ hz₀
      exact hφ congr($h0 ⟨z, hz⟩)
  have hmove : ∀ {u : End F V} {d : Tor v} (hu : Twists Zs T u d.r) (g : G), ∀ ψ ∈ E g,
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
  have hn1 : 1 ≤ n + 1 := by omega
  obtain ⟨e, hsw⟩ := exists_eig_swap h he hz₀ hφ hζ1 hζ2
  have hcmove : ∀ (g : G), ∀ ψ ∈ E g, pre (c.restrict hc) ψ ∈ E (swapR hn1 e g) := by
    intro g ψ hψ x hx z
    have hx' := Dp2.swp hx
    have e1 : c.restrict hc ⟨T x z, h.mem x hx z z.2⟩ =
        ⟨T (swp x) (c.restrict hc z), h.mem _ hx' _ (hc z z.2)⟩ := Subtype.ext (hcT x z)
    rw [pre_apply, pre_apply, e1, hψ _ hx']
    congr 1
    simp only [ζg]
    have hm := (liftR g).r_mem
    have hm2 : Dp2 0 ((liftR g).r.2, (liftR g).r.1) := ⟨hm.2, hm.1⟩
    rw [show sc (liftR g).r (swp x) = swp (sc ((liftR g).r.2, (liftR g).r.1) x) by
        ext <;> simp [sc, swp],
      hsw _ (sc_mem hm2 hx), sc_sc]
    refine eig_congr h he hz₀ hφ (sc_mem (liftR _).r_mem hx) ?_
    rw [sc_comm _ x, sc_comm (liftR _).r x, ← sc_sub]
    exact (dp2_swapR hn1 e g).mul_left hx
  have hord : orderOf ((Tor.rr v (n + 1)).rangeRestrict τ) = v.prime ^ (n + 1 - k) := by
    rw [← Subgroup.orderOf_coe]; exact hP.orderOf_rr hk
  obtain ⟨S, hS, hcard⟩ := hP.famR hk hm e
  have hcong := cyc_swapR hP hn1 e
  have hrk := le_rank_quad (k := L) (t := pre (t.restrict ht.mem)) (s := pre (s.restrict hs.mem))
    (c := pre (c.restrict hc)) hind hE hS hcong (swapR_mul hP hn1 e) (hmove ht) (hmove hs) hcmove fun g ψ _ => by
      rw [hord, pre_pow]
      refine LinearMap.ext fun z => congrArg ψ (Subtype.ext ?_)
      rw [Module.End.pow_restrict]
      exact htr z z.2
  have hr0 : ((v.prime ^ (n + 1 - k) : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hp
  have hfin := finrank_le_qRank (L := L) hZ ht.mem hs.mem hc hts htc hr0 htr
  exact hcard.trans (Nat.mul_le_mul_left _ (hrk.trans hfin))

end

end LayerLib.AB
