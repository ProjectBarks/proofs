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

public import QuaternionKernel.Trees.Setup

/-!
# The orders `O_ξ` of a `Setup` and the action of `G(k)`
-/

@[expose] public section

namespace QuaternionKernel.Trees

open NumberField IsDedekindDomain
open QuaternionKernel.Algebra (gsmul IsLat locz mem_of_forall_locz le_locz locz_mono inOS_iff_locz)

noncomputable section

set_option linter.unusedSectionVars false

section Gen
variable {k : Type} [Field k] [NumberField k] {a b : k}

/-- A submodule sandwiched between two multiples of a lattice is a lattice. -/
theorem isLat_between {L M : Submodule (𝓞 k) (Quat a b)} (hL : IsLat L) {c d : k}
    (hc : c ≠ 0) (hd : d ≠ 0) (h1 : ∀ x ∈ L, c • x ∈ M) (h2 : ∀ x ∈ M, d • x ∈ L) :
    IsLat M :=
  (hL.scaled hc).of_le (hL.scaled (inv_ne_zero hd)).fg
    (fun x hx => (Algebra.mem_scale_iff (inv_ne_zero hd)).2 (by rw [inv_inv]; exact h2 x hx))
    (Algebra.scale_le h1)

theorem exists_smul_le {L M : Submodule (𝓞 k) (Quat a b)} (hL : IsLat L) (hM : M.FG) :
    ∃ r : 𝓞 k, r ≠ 0 ∧ ∀ x ∈ M, (r : k) • x ∈ L :=
  let ⟨r, hr, h⟩ := hL.exists_smul_le hM
  ⟨r, Algebra.ne_zero_of_map hr, fun _ hx => h (Algebra.smul_mem_scale _ hx)⟩

theorem smul_mem_locz {v : Place k} {L : Submodule (𝓞 k) (Quat a b)} {x : Quat a b}
    (r : 𝓞 k) (hx : x ∈ locz v L) : (r : k) • x ∈ locz v L := by
  rw [← gsmul]; exact (locz v L).smul_mem r hx

/-- The lattice agreeing with `O` at the places of `W` and with `P` elsewhere. -/
def glue (O P : Submodule (𝓞 k) (Quat a b)) (W : Finset (Place k)) :
    Submodule (𝓞 k) (Quat a b) where
  carrier := {x | InOS P (W : Set (Place k)) x ∧ ∀ i : W, x ∈ locz i.1 O}
  add_mem' hx hy := ⟨inOS_add hx.1 hy.1, fun i => add_mem (hx.2 i) (hy.2 i)⟩
  zero_mem' := ⟨inOS_of_mem P.zero_mem, fun _ => zero_mem _⟩
  smul_mem' r _ hx := ⟨inOS_smul r hx.1, fun i => (locz i.1 O).smul_mem r (hx.2 i)⟩

theorem locz_mul {v : Place k} {O : Submodule (𝓞 k) (Quat a b)} (hO : IsOrder O)
    {x y : Quat a b} (hx : x ∈ locz v O) (hy : y ∈ locz v O) : x * y ∈ locz v O := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  exact ⟨s * t, Algebra.notMem_mul hs ht, by
    rw [← smul_mul_smul_comm]; exact hO.mul_mem _ hx _ hy⟩

/-- If `O` is maximal and `c O ⊆ P` for `c` supported on `W`, then `P ⊆ O_W`. -/
theorem inOS_of_maxOrder {O P : Submodule (𝓞 k) (Quat a b)} (hO : IsMaxOrder O)
    (hP : IsOrder P) {W : Finset (Place k)} {c : 𝓞 k} (hc : Supp (W : Set (Place k)) c)
    (hcP : ∀ x ∈ O, c • x ∈ P) {x : Quat a b} (hx : x ∈ P) :
    InOS O (W : Set (Place k)) x := by
  obtain ⟨r, hr, hrO⟩ := exists_smul_le (isLat_of hO.1) hP.fg
  have hle : O ≤ glue O P W := fun y hy => ⟨⟨c, hc, hcP y hy⟩, fun i => le_locz _ _ hy⟩
  have hN : IsOrder (glue O P W) := by
    have hlat : IsLat (glue O P W) := isLat_between (isLat_of hO.1) one_ne_zero (coe_ne hr)
      (fun y hy => by rw [one_smul]; exact hle hy) fun y hy => mem_of_forall_locz fun v => by
        by_cases hv : v ∈ W
        · exact smul_mem_locz r (hy.2 ⟨v, hv⟩)
        · obtain ⟨s, hs, hsy⟩ := (inOS_iff_locz (isLat_of hP)).1 hy.1 v hv
          exact ⟨s, hs, by rw [gsmul, smul_comm, ← gsmul]; exact hrO _ hsy⟩
    exact Algebra.isOrder_iff.2 ⟨hlat, hle hO.1.one_mem, fun _ _ h1 h2 =>
      ⟨InOS.mul hP h1.1 h2.1, fun i => locz_mul hO.1 (h1.2 i) (h2.2 i)⟩⟩
  obtain ⟨s, hs, hsv⟩ := exists_supp_ge W fun i => ordv i.1 (r : k)
  have hsx : s • x ∈ O := by
    refine hO.2 hN hle ⟨inOS_smul s (inOS_of_mem hx), fun i => ?_⟩
    have hq : i.1.valuation k ((s : k) / r) ≤ 1 := by
      rw [valuation_le_one_iff, ordv_div _ (coe_ne hs.1) (coe_ne hr)]
      have := hsv i; omega
    obtain ⟨t, ht, u, hu⟩ := Algebra.exists_den_of_le_one ((Algebra.norm_emb_le_iff _ _).2 hq)
    refine ⟨t, ht, ?_⟩
    have e : t • s • x = u • (r : k) • x := by
      rw [gsmul, gsmul, gsmul, smul_smul, smul_smul]
      congr 1
      change _ = algebraMap (𝓞 k) k u * r
      rw [hu]; field_simp [coe_ne hr]
    rw [e]; exact O.smul_mem u (hrO x hx)
  exact ⟨s, hs, hsx⟩

end Gen

variable {Z : Setup} [Split Z]

theorem alg_mem_OS (r : 𝓞 Z.k) : algebraMap Z.k Z.D r ∈ (sys Z).OS :=
  inOS_of_mem (alg_mem Z.isOrder r)

/-! ### The orders -/

/-- The order `O_ξ`. -/
def ord (x : TZ Z) : Submodule (𝓞 Z.k) Z.D where
  carrier := (sys Z).ord x
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r y hy := by
    refine ⟨inOS_smul r hy.1, fun i => ?_⟩
    rw [gsmul, Sys.ρ_smul]
    exact (Near.smul (bd_emb_int i.1 r) (hy.2 i)).mono le_rfl

theorem mem_ord {x : TZ Z} {y : Z.D} : y ∈ ord x ↔ Z.InS y ∧ ∀ i, Pres (x i) (rho Z i y) :=
  Iff.rfl

theorem inS_of_mem_ord {x : TZ Z} {y : Z.D} (h : y ∈ ord x) : Z.InS y := h.1

/-- A common multiple of `O_ξ` and `O_ξ'` supported on `S`. -/
theorem exists_supp_ord (x y : TZ Z) : ∃ s : 𝓞 Z.k, Supp (Z.S : Set (Place Z.k)) s ∧
    ∀ z ∈ ord x, s • z ∈ ord y := by
  obtain ⟨s, hs, hsv⟩ := exists_supp_ge Z.S fun i => dst (x i) (y i)
  exact ⟨s, hs, fun z hz => by
    rw [gsmul]
    exact Sys.smul_mem_ord_of_mem (alg_mem_OS s) (fun i _ => by rw [ordF_eq]; exact hsv i) hz⟩

theorem O_le_ord_o : Z.O ≤ ord (o (FZ Z)) := fun _ hy =>
  Sys.mem_ord_o.2 ⟨inOS_of_mem hy, mbd_rho hy⟩

/-- Some fixed integer carries every element with integral image at `i` into `O_(i)`. -/
theorem exists_den_rho (i : Z.S) : ∃ r : 𝓞 Z.k, r ≠ 0 ∧ ∀ y : Z.D, MBd 0 (rho Z i y) →
    r • y ∈ locz i.1 Z.O := by
  obtain ⟨C, hC, h⟩ := Algebra.exists_bd_ofM (spl Z i).symm.toLinearMap
  obtain ⟨D, hD, h'⟩ := ((isLat_of Z.isOrder).isLat_comp i.1).nbhd
  obtain ⟨n, hn⟩ := Algebra.exists_pi_pow_le (v := i.1) (div_pos hD hC)
  have hr : Algebra.unif i.1 ≠ 0 := fun e => unif_ne (K := Kv i.1) (by
    change emb i.1 (Algebra.unif i.1 : Z.k) = 0; simp [e])
  refine ⟨Algebra.unif i.1 ^ n, pow_ne_zero _ hr, fun y hy => ?_⟩
  rw [← Algebra.qemb_mem_comp (isLat_of Z.isOrder), Algebra.qemb_smul]
  have hb := h 1 (rho Z i y) zero_le_one (mbd_zero_iff.1 hy)
  have e : (spl Z i).symm.toLinearMap (rho Z i y) = Algebra.qemb i.1 y :=
    (spl Z i).symm_apply_apply _
  rw [e, one_mul] at hb
  refine h' _ ((hb.smul _).mono ?_)
  have e2 : Algebra.emb i.1 (algebraMap (𝓞 Z.k) Z.k (Algebra.unif i.1 ^ n)) = Algebra.pi i.1 ^ n := by
    rw [map_pow (algebraMap (𝓞 Z.k) Z.k), map_pow]
  rw [e2]
  exact (le_div_iff₀ hC).1 hn

/-- A fixed multiple of `O_o` lies in `O`. -/
theorem exists_den_o : ∃ r : 𝓞 Z.k, r ≠ 0 ∧ ∀ y ∈ ord (o (FZ Z)), (r : Z.k) • y ∈ Z.O := by
  classical
  choose r hr h using exists_den_rho (Z := Z)
  refine ⟨∏ i, r i, Finset.prod_ne_zero_iff.2 fun i _ => hr i, fun y hy => ?_⟩
  obtain ⟨⟨w, hw, hwy⟩, hm⟩ := Sys.mem_ord_o.1 hy
  rw [← gsmul]
  refine mem_of_forall_locz fun v => ?_
  by_cases hv : v ∈ Z.S
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ ⟨v, hv⟩)
    rw [ht, mul_comm, mul_smul]
    exact Submodule.smul_mem _ t (h ⟨v, hv⟩ y (hm _))
  · exact Submodule.smul_mem _ _ ⟨w, fun h => hv (hw.2 v h), hwy⟩

theorem isOrder_ord (x : TZ Z) : IsOrder (ord x) := by
  obtain ⟨s, hs, h1⟩ := exists_supp_ord (o (FZ Z)) x
  obtain ⟨t, ht, h2⟩ := exists_supp_ord x (o (FZ Z))
  obtain ⟨r, hr, h3⟩ := exists_den_o (Z := Z)
  have hlat : IsLat (ord x) := isLat_between (isLat_of Z.isOrder) (coe_ne hs.1)
    (mul_ne_zero (coe_ne hr) (coe_ne ht.1))
    (fun z hz => by rw [← gsmul]; exact h1 z (O_le_ord_o hz))
    fun z hz => by rw [mul_smul, ← gsmul t]; exact h3 _ (h2 z hz)
  exact ⟨hlat.fg, ((sys Z).ord x).one_mem, fun _ h1 _ h2 => ((sys Z).ord x).mul_mem h1 h2,
    hlat.span_eq_top⟩

/-- `O_o = O`. -/
theorem ord_o : ord (o (FZ Z)) = Z.O :=
  le_antisymm (Z.maxO.2 (isOrder_ord _) O_le_ord_o) O_le_ord_o

theorem mem_O_iff {y : Z.D} : y ∈ Z.O ↔ Z.InS y ∧ ∀ i, MBd 0 (rho Z i y) := by
  rw [← ord_o]; exact Sys.mem_ord_o

/-- Every `O_ξ` is a maximal order. -/
theorem isMaxOrder_ord (x : TZ Z) : IsMaxOrder (ord x) := by
  refine ⟨isOrder_ord x, fun P hP hle y hy => ?_⟩
  obtain ⟨s, hs, h1⟩ := exists_supp_ord (o (FZ Z)) x
  have hPS : ∀ z ∈ P, Z.InS z := fun z hz =>
    inOS_of_maxOrder Z.maxO hP hs (fun w hw => hle (h1 w (O_le_ord_o hw))) hz
  obtain ⟨r, hr, h2⟩ := exists_smul_le (isLat_of Z.isOrder) hP.fg
  have := (dense Z).eq_ord_of_le (x := x) (P := (Algebra.isOrder_iff.1 hP).toSubring)
    (fun _ h => hle h) (fun z hz => hPS z hz) (coe_ne hr) fun z hz => O_le_ord_o (h2 z hz)
  have hy' : y ∈ (Algebra.isOrder_iff.1 hP).toSubring := hy
  rw [this] at hy'
  exact hy'

theorem ord_injective : Function.Injective (ord (Z := Z)) := fun x y h =>
  (dense Z).eq_of_ord_le (x := x) (y := y) fun z hz => (h.le hz : z ∈ ord y)

theorem star_mem_ord {x : TZ Z} {y : Z.D} (h : y ∈ ord x) : star y ∈ ord x :=
  (Algebra.isOrder_iff.1 (isOrder_ord x)).gstar h

/-- `O_ξ ⊗ O_{k,S} = O_S`. -/
theorem inOS_ord_iff (x : TZ Z) {y : Z.D} :
    InOS (ord x) (Z.S : Set (Place Z.k)) y ↔ Z.InS y := by
  constructor
  · rintro ⟨s, hs, h⟩; exact inOS_of_smul hs h.1
  · rintro ⟨s, hs, h⟩
    obtain ⟨t, ht, h'⟩ := exists_supp_ord (o (FZ Z)) x
    exact ⟨t * s, ht.mul hs, by rw [mul_smul]; exact h' _ (O_le_ord_o h)⟩

theorem gammaW_ord (x : TZ Z) : gammaW (isOrder_ord x) (Z.S : Set (Place Z.k)) = Z.Gamma := by
  ext g
  exact and_congr (inOS_ord_iff x) (inOS_ord_iff x)

/-- `O_ξ` agrees with `O` outside `S`. -/
theorem locz_ord (x : TZ Z) {v : Place Z.k} (hv : v ∉ Z.S) : locz v (ord x) = locz v Z.O := by
  have key : ∀ {L M : Submodule (𝓞 Z.k) Z.D}, IsLat M →
      (∀ y ∈ L, InOS M (Z.S : Set (Place Z.k)) y) → locz v L ≤ locz v M := by
    rintro L M hM h y ⟨s, hs, hsy⟩
    obtain ⟨t, ht, hty⟩ := (inOS_iff_locz hM).1 (h _ hsy) v hv
    exact ⟨t * s, Algebra.notMem_mul ht hs, by rwa [mul_smul]⟩
  exact le_antisymm (key (isLat_of Z.isOrder) fun _ => inS_of_mem_ord)
    (key (isLat_of (isOrder_ord x)) fun _ h => (inOS_ord_iff x).2 (inOS_of_mem h))

/-- An element of an ideal outside every place of `W`. -/
theorem exists_avoid {k : Type} [Field k] [NumberField k] (W : Finset (Place k))
    {J : Ideal (𝓞 k)} (hJ : J ≠ ⊥) (h : ∀ i : W, ¬ J ≤ i.1.asIdeal) :
    ∃ t ∈ J, t ≠ 0 ∧ ∀ i : W, t ∉ i.1.asIdeal := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨⟨v₀, hv₀⟩⟩
  · obtain ⟨t, ht, ht0⟩ := (Submodule.ne_bot_iff _).1 hJ
    exact ⟨t, ht, ht0, fun i => absurd i.2 (Finset.notMem_empty _)⟩
  choose a ha ha' using fun i : W => IsConcreteLE.not_le_iff_exists.1 (h i)
  choose e he using fun i : W => exists_crt W (fun _ => 1) fun j => if j = i then 1 else 0
  have key : ∀ i : W, ∑ j, e j * a j ∉ i.1.asIdeal := fun i hmem => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, Finset.sum_eq_single i] at hmem
    · have h1 := he i i
      rw [ite_eq_left rfl, pow_one, ← Ideal.Quotient.eq, map_one] at h1
      rw [map_mul, h1, one_mul, Ideal.Quotient.eq_zero_iff_mem] at hmem
      exact ha' i hmem
    · intro j _ hj
      have h1 := he j i
      rw [ite_eq_right (Ne.symm hj), pow_one, sub_zero] at h1
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 h1, zero_mul]
    · simp
  exact ⟨_, J.sum_mem fun j _ => J.mul_mem_left _ (ha j),
    fun h0 => key ⟨v₀, hv₀⟩ (h0 ▸ zero_mem _), key⟩

/-- Split off the part of `r` supported on `W`: `r ∣ t s` with `s` supported on `W` and
`t` prime to `W`. -/
theorem exists_split_den {k : Type} [Field k] [NumberField k] (W : Finset (Place k))
    {r : 𝓞 k} (hr : r ≠ 0) : ∃ t s : 𝓞 k, t ≠ 0 ∧ (∀ i : W, t ∉ i.1.asIdeal) ∧
      Supp (W : Set (Place k)) s ∧ r ∣ t * s := by
  obtain ⟨s, hs, hsv⟩ := exists_supp_ge W fun i => ordv i.1 (r : k)
  let J : Ideal (𝓞 k) := Submodule.comap (LinearMap.mulRight (𝓞 k) s) (Ideal.span {r})
  have hJ : ∀ t, t ∈ J ↔ r ∣ t * s := fun t => Ideal.mem_span_singleton
  have hJ0 : J ≠ ⊥ := fun e => hr (by
    have : r ∈ J := (hJ r).2 (dvd_mul_right _ _); rwa [e] at this)
  obtain ⟨t, ht, ht0, htW⟩ := exists_avoid W hJ0 fun i hle => by
    have hq : i.1.valuation k ((s : k) / r) ≤ 1 := by
      rw [valuation_le_one_iff, ordv_div _ (coe_ne hs.1) (coe_ne hr)]
      have := hsv i; omega
    obtain ⟨t, ht, u, hu⟩ := Algebra.exists_den_of_le_one ((Algebra.norm_emb_le_iff _ _).2 hq)
    refine ht (hle ((hJ t).2 ⟨u, RingOfIntegers.ext ?_⟩))
    change algebraMap (𝓞 k) k (t * s) = algebraMap (𝓞 k) k (r * u)
    rw [map_mul, map_mul, hu]
    have : algebraMap (𝓞 k) k r ≠ 0 := coe_ne hr
    field_simp
  exact ⟨t, s, ht0, htW, hs, (hJ t).1 ht⟩

theorem pres_smul_int {x : TZ Z} (i : Z.S) (r : 𝓞 Z.k) {y : Z.D} (h : Pres (x i) (rho Z i y)) :
    Pres (x i) (rho Z i (r • y)) := by
  have := Near.smul (bd_emb_int i.1 r) h
  rw [gsmul, ← sys_ρ, Sys.ρ_smul]; exact this

theorem pres_of_smul_int {x : TZ Z} (i : Z.S) {r : 𝓞 Z.k} (hr : r ∉ i.1.asIdeal) {y : Z.D}
    (h : Pres (x i) (rho Z i (r • y))) : Pres (x i) (rho Z i y) := by
  have hr0 : r ≠ 0 := fun e => hr (e ▸ zero_mem _)
  have he : ex (algebraMap Z.k (FZ Z i) r) = 0 := by
    rw [ex_alg, ordF_eq, (ordv_eq_zero_iff _ hr0).2 hr, neg_zero]
  rw [gsmul, ← sys_ρ, Sys.ρ_smul, Pres, ← he, ← add_zero (ex _),
    ] at h
  exact (near_smul_left (alg_ne (F := FZ Z) i (coe_ne hr0))).1 h

/-- At `i`, the localization of `O_ξ` consists of the elements preserving `ξ_i`. -/
theorem mem_locz_ord (x : TZ Z) (i : Z.S) {y : Z.D} :
    y ∈ locz i.1 (ord x) ↔ Pres (x i) (rho Z i y) := by
  classical
  refine ⟨fun ⟨s, hs, h⟩ => pres_of_smul_int i hs (h.2 i), fun h => ?_⟩
  obtain ⟨r, hr, hry⟩ := (isLat_of (isOrder_ord x)).full y
  rw [← Algebra.rsmul] at hry
  obtain ⟨t, s, ht0, htW, hs, u, hu⟩ := exists_split_den Z.S (Algebra.ne_zero_of_map hr)
  have hty : Z.InS (t • y) := inOS_of_smul hs (by
    rw [smul_smul, mul_comm, hu, mul_comm, mul_smul]; exact inOS_smul u hry.1)
  -- clear the other places of `S`
  choose n hn using fun j : Z.S => exists_near (x j) (rho Z j (t • y))
  let w : 𝓞 Z.k := gens Z.S fun j => if j = i then 0 else (n j).toNat
  have hw : Supp (Z.S : Set (Place Z.k)) w := supp_gens _ _
  have hwi : w ∉ i.1.asIdeal := (ordv_eq_zero_iff _ hw.1).1 (by simp [w, ordv_gens])
  refine ⟨w * t, Algebra.notMem_mul hwi (htW i), ?_⟩
  rw [mul_smul]
  refine ⟨inOS_smul w hty, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; exact pres_smul_int j w (pres_smul_int j t h)
  · rw [gsmul, Sys.ρ_smul]
    have hb : Bd (-(n j).toNat) (algebraMap Z.k (FZ Z j) w) := by
     refine (bd_iff (alg_ne (F := FZ Z) j (coe_ne hw.1))).2 ?_
     rw [ex_alg, ordF_eq, ordv_gens, ite_eq_right hj]
     have h1 : (1 : ℤ) ≤ classNumber Z.k := by exact_mod_cast classNumber_pos Z.k
     have := le_mul_of_one_le_left (Int.natCast_nonneg (n j).toNat) h1
     omega
    exact ((hn j).smul hb).mono (by omega)

/-- A common denominator supported on `S` for elements with bounded displacements. -/
theorem exists_supp_smul_mem (x : TZ Z) (a : ℕ) : ∃ s : 𝓞 Z.k,
    Supp (Z.S : Set (Place Z.k)) s ∧ ∀ y, Z.InS y → (∀ i, Near a (x i) (rho Z i y)) →
      s • y ∈ ord x := by
  obtain ⟨s, hs, hsv⟩ := exists_supp_ge Z.S fun _ => a
  refine ⟨s, hs, fun y hy hn => ⟨inOS_smul s hy, fun i => ?_⟩⟩
  rw [gsmul, Sys.ρ_smul]
  have hb : Bd (-a) (algebraMap Z.k (FZ Z i) s) :=
    (bd_iff (alg_ne (F := FZ Z) i (coe_ne hs.1))).2 (by rw [ex_alg, ordF_eq]; have := hsv i; omega)
  exact ((hn i).smul hb).mono (by omega)

/-! ### The action -/

/-- The action of `G(k)` on `Tr`. -/
def act (g : Z.G) (x : TZ Z) : TZ Z := (sys Z).mv (toU g) x

/-- The action of `Dˣ` on `Tr`. -/
def actU (g : Z.Dˣ) (x : TZ Z) : TZ Z := (sys Z).mv g x

variable (Z) in
/-- The action of `G(k)` as an instance. -/
@[reducible] def actInst : MulAction Z.G (TZ Z) := (sys Z).mulAction toU

variable (Z) in
/-- The map `G(k) → G_f`. -/
def toGfZ : Z.G →* GfZ Z := (sys Z).toGf toU fun g => g.norm_eq

theorem toGfZ_smul (g : Z.G) (x : TZ Z) : toGfZ Z g • x = act g x :=
  (sys Z).toGf_smul toU (fun g => g.norm_eq) g x

@[simp] theorem act_one (x : TZ Z) : act (1 : Z.G) x = x := by rw [act, map_one, Sys.mv_one]

theorem act_mul (g h : Z.G) (x : TZ Z) : act (g * h) x = act g (act h x) := by
  rw [act, map_mul, Sys.mv_mul]; rfl

@[simp] theorem act_inv_act (g : Z.G) (x : TZ Z) : act g⁻¹ (act g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

@[simp] theorem act_act_inv (g : Z.G) (x : TZ Z) : act g (act g⁻¹ x) = x := by
  rw [← act_mul, mul_inv_cancel, act_one]

@[simp] theorem dst_act (g : Z.G) (x y : TZ Z) (i : Z.S) :
    dst (act g x i) (act g y i) = dst (x i) (y i) := (sys Z).dst_mv _ _ _ _

theorem same_act (g : Z.G) (x : TZ Z) : Same x (act g x) := (sys Z).same_mv (g := toU g) g.norm_eq x

theorem even_dst_actU (g : Z.Dˣ) (x : TZ Z) (i : Z.S) :
    Even (dst (x i) (actU g x i)) ↔ Even (ordv i.1 (nrd (g : Z.D))) := by
  rw [← ordF_eq]; exact (sys Z).even_dst_mv_iff _ _ _

/-- `O_{gξ} = g O_ξ g⁻¹`. -/
theorem mem_ord_act (g : Z.Gamma) {x : TZ Z} {y : Z.D} :
    y ∈ ord (act g.1 x) ↔ star g.1.val * y * g.1.val ∈ ord x :=
  Sys.mem_ord_mv (g := toU g.1) g.2.1 g.2.2

theorem conj_mem_ord_act (g : Z.Gamma) {x : TZ Z} {y : Z.D} :
    g.1.val * y * star g.1.val ∈ ord (act g.1 x) ↔ y ∈ ord x :=
  Sys.conj_mem_ord_mv (g := toU g.1) g.2.1 g.2.2

/-- The stabilizer of `ξ` in `Γ` consists of the norm-one elements of `O_ξ`. -/
theorem act_eq_iff (g : Z.Gamma) (x : TZ Z) : act g.1 x = x ↔ g.1.val ∈ ord x :=
  Sys.mv_eq_iff (g := toU g.1) g.1.norm_eq g.2.1 x

/-- Every point is `g o` for some `g ∈ O` with `ord_i (nrd g) = d(o_i, ξ_i)`. -/
theorem exists_actU_o (x : TZ Z) : ∃ g : Z.Dˣ, (g : Z.D) ∈ Z.O ∧ actU g (o (FZ Z)) = x ∧
    ∀ i : Z.S, ordv i.1 (nrd (g : Z.D)) = dst (root (Kv i.1)) (x i) := by
  obtain ⟨g, h1, h2, h3⟩ := (dense Z).exists_mv_o x
  exact ⟨g, ord_o (Z := Z) ▸ (h1 : (g : Z.D) ∈ ord (o (FZ Z))), h2,
    fun i => by rw [← ordF_eq]; exact h3 i⟩

/-! ### Displacement -/

/-- `d(ξ_i, g ξ_i) ≤ 2a` iff `c g` preserves `ξ_i`, for any `c` of valuation `a`. -/
theorem dst_act_le_iff (g : Z.G) (x : TZ Z) (i : Z.S) {c : Z.k} {a : ℕ}
    (hc : i.1.valuation Z.k c = WithZero.exp (-(a : ℤ))) :
    dst (x i) (act g x i) ≤ 2 * a ↔ Pres (x i) (rho Z i (c • g.val)) := by
  obtain ⟨h0, h1⟩ := ordv_of_valuation _ hc
  exact Sys.dst_mv_le_iff (g := toU g) g.norm_eq x i h0 (by rw [ordF_eq, h1, neg_neg])

/-- Upper bound on the displacement from any denominator. -/
theorem dst_act_le (g : Z.G) {x : TZ Z} (i : Z.S) {s : 𝓞 Z.k} (hs : s ≠ 0)
    (h : s • g.val ∈ ord x) {a : ℕ} (ha : WithZero.exp (-(a : ℤ)) ≤ i.1.valuation Z.k s) :
    dst (x i) (act g x i) ≤ 2 * a := by
  rw [gsmul] at h
  rw [valuation_eq _ (coe_ne hs), WithZero.exp_le_exp] at ha
  exact Sys.dst_mv_le_of_mem (g := toU g) g.norm_eq (coe_ne hs) h i (by rw [ordF_eq]; omega)

/-- Lower bound on the displacement from the trace. -/
theorem le_dst_act (g : Z.G) (x : TZ Z) (i : Z.S) {a : ℕ}
    (ht : WithZero.exp (a : ℤ) ≤ i.1.valuation Z.k g.tr) : 2 * a ≤ dst (x i) (act g x i) := by
  have h0 : g.tr ≠ 0 := fun e => by
    rw [e, map_zero] at ht; exact WithZero.exp_ne_zero (le_zero_iff.1 ht)
  rw [valuation_eq _ h0, WithZero.exp_le_exp] at ht
  exact Sys.le_dst_mv_of_trd (g := toU g) g.norm_eq x i h0 (by rw [ordF_eq]; change ordv i.1 g.tr ≤ _; omega)

/-- Exact displacement in the form of Lemma 17. -/
theorem dst_act_eq (g : Z.G) {x : TZ Z} (i : Z.S) {s : 𝓞 Z.k} {a : ℕ}
    (hs : i.1.valuation Z.k s = WithZero.exp (-(a : ℤ))) (h : s • g.val ∈ ord x)
    (ht : i.1.valuation Z.k g.tr = WithZero.exp (a : ℤ)) : dst (x i) (act g x i) = 2 * a :=
  le_antisymm (dst_act_le g i (Algebra.ne_zero_of_map (ordv_of_valuation _ hs).1) h hs.ge)
    (le_dst_act g x i ht.ge)

/-- `s g ∈ O_ξ` iff every displacement is at most `2 ord_i s`. -/
theorem smul_mem_ord_iff (g : Z.Gamma) (x : TZ Z) {s : 𝓞 Z.k} (hs : s ≠ 0) :
    s • g.1.val ∈ ord x ↔ ∀ i, (dst (x i) (act g.1 x i) : ℤ) ≤ 2 * ordv i.1 s := by
  have hS : (s : Z.k) • ((toU g.1 : Z.Dˣ) : Z.D) ∈ (sys Z).OS := by
    rw [← gsmul]; exact inOS_smul s g.2.1
  rw [gsmul]
  refine (Sys.smul_mem_ord_iff (g := toU g.1) g.1.norm_eq (coe_ne hs) hS
    (a := fun i => (ordv i.1 s).toNat) fun i => ?_).trans (forall_congr' fun i => ?_)
  · rw [ordF_eq, Int.toNat_of_nonneg (ordv_nonneg _ _)]
  · have := ordv_nonneg i.1 s
    change dst (x i) (act g.1 x i) ≤ 2 * (ordv i.1 s).toNat ↔ _
    omega

/-- Elements of `Γ` with bounded displacement have a common denominator. -/
theorem exists_den_of_dst_le (x : TZ Z) (R : ℕ) : ∃ s : 𝓞 Z.k,
    Supp (Z.S : Set (Place Z.k)) s ∧ ∀ g : Z.Gamma, (∀ i, dst (x i) (act g.1 x i) ≤ 2 * R) →
      s • g.1.val ∈ ord x := by
  obtain ⟨s, hs, h⟩ := exists_supp_smul_mem x R
  exact ⟨s, hs, fun g hg => h _ g.2.1 fun i =>
    (dst_le_iff_near ((sys Z).dex_act_of_one (g := toU g.1) g.1.norm_eq i) _ R).1 (hg i)⟩

/-- The kernel at `(ξ, g ξ)` in the situation of Lemma 17. -/
theorem Wt_act (g : Z.G) {x : TZ Z} {j : Z.S → ℕ}
    (h : ∀ i : Z.S, i.1.valuation Z.k g.tr = WithZero.exp (j i : ℤ) ∧
      ∃ s : 𝓞 Z.k, i.1.valuation Z.k s = WithZero.exp (-(j i : ℤ)) ∧ s • g.val ∈ ord x)
    (T : ℕ) : Wt T x (act g x) = dens (qs (FZ Z)) T j :=
  Wt_eq_dens T fun i => let ⟨ht, _, hs, hm⟩ := h i; dst_act_eq g i hs hm ht

theorem Wt_act_act (T : ℕ) (g : Z.G) (x y : TZ Z) : Wt T (act g x) (act g y) = Wt T x y :=
  (sys Z).Wt_mv_mv T _ x y

end

end QuaternionKernel.Trees
