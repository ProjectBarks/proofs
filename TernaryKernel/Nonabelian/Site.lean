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

public import TernaryKernel.Layers.Assemble
public import TernaryKernel.Nonabelian.Win

/-!
# The nonabelian window at one place
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

namespace LayerLib.NL

open TernaryKernel CoreLib MulAut Socle

noncomputable section

variable {Z : Setup} {W : Ctx Z} {Φ : Type} [Group Φ] [Fintype Φ] [IsSimpleGroup Φ]

/-- The data of a nonabelian layer at one place. -/
structure NSite (S : Site W) (L : Socle W.X.θ Φ) where
  hL : IsOpen (L.base.ker : Set W.X.C)
  hK : ∀ g ∈ Cg S.v 0, S.inc g ∈ L.stab
  hmov : ∃ g, S.inc g ∉ L.stab
  a : ℕ
  n : Lev
  hn : n.1 ∣ S.d.mfix
  ha : ∀ g ∈ Cg S.v a, S.inc g ∈ L.innerAt L.i₀
  hout : ∀ x ∈ W.Uo S.v n, x ∈ L.innerAt L.i₀
  hN : ¬ S.v.prime ∣ Nat.card (MulAut Φ)

/-- A chosen witness. -/
def pick {α : Type} [Inhabited α] (P : α → Prop) : α := Classical.epsilon P

theorem pick_eq {α : Type} [Inhabited α] {P : α → Prop} {z : α} (h : P z)
    (hu : ∀ z', P z' → z' = z) : pick P = z := hu _ (Classical.epsilon_spec ⟨z, h⟩)

namespace NSite

variable {S : Site W} {L : Socle W.X.θ Φ} (D : NSite S L)
include D

/-! ## The stabilizer -/

omit D in
theorem ext' {x y : W.X.A} (h1 : S.cmp x = S.cmp y) (h2 : S.out x = S.out y) : x = y := by
  rw [← S.inc_cmp_mul_out x, ← S.inc_cmp_mul_out y, h1, h2]

omit D in
theorem cmp_of_Uo {m : Lev} {c : W.X.A} (hc : c ∈ W.Uo S.v m) : S.cmp c = 1 := by
  change S.e _ = 1; rw [(W.mem_Uo.1 hc).2, map_one]

theorem proj_ne_top : L.stab.map S.cmp ≠ ⊤ := by
  intro h
  have : (L.stab.comap S.inc).Normal := ⟨fun g hg q => by
    obtain ⟨z, hz, rfl⟩ : q ∈ L.stab.map S.cmp := h ▸ Subgroup.mem_top q
    rw [Subgroup.mem_comap]
    have e : S.inc (S.cmp z * g * (S.cmp z)⁻¹) = z * S.inc g * z⁻¹ :=
      ext' (S := S) (by simp [S.cmp_inc]) (by simp [S.out_inc])
    rw [e]; exact mul_mem (mul_mem hz hg) (inv_mem hz)⟩
  have htop := eq_top_of_normal (N := L.stab.comap S.inc) D.hK
  obtain ⟨g, hg⟩ := D.hmov
  exact hg (show g ∈ L.stab.comap S.inc from htop ▸ Subgroup.mem_top g)

theorem dp_of_mem {c : W.X.A} (hc : S.cmp c = 1) {w : Kv S.v × Kv S.v}
    (h : c * S.inc (un w) ∈ L.stab) : Dp2 0 w := by
  refine (un_mem_iff_of_ne_top (H := L.stab.map S.cmp)
    (fun g hg => ⟨_, D.hK g hg, S.cmp_inc g⟩) D.proj_ne_top w).1 ⟨_, h, ?_⟩
  rw [map_mul, hc, one_mul, S.cmp_inc]

/-! ## Points -/

omit D in
/-- The representative of a point. -/
def rep (e : ℕ) (c : W.X.A) (x : Kv S.v × Kv S.v) : W.X.A := c * S.inc (un x * bb S.v e)

omit D in
/-- The point `c un(x) bb^e i₀`. -/
def pt (e : ℕ) (c : W.X.A) (x : Kv S.v × Kv S.v) : L.Idx := rep e c x • L.i₀

omit D in
theorem cmp_rep (e : ℕ) {c : W.X.A} (hc : S.cmp c = 1) (x : Kv S.v × Kv S.v) :
    S.cmp (rep e c x) = un x * bb S.v e := by rw [rep, map_mul, hc, one_mul, S.cmp_inc]

omit D in
theorem out_rep (e : ℕ) (c : W.X.A) (x : Kv S.v × Kv S.v) : S.out (rep e c x) = S.out c := by
  rw [rep, map_mul, S.out_inc, mul_one]

theorem dp_of_pt_eq {e : ℕ} {c c' : W.X.A} (hc : c ∈ W.Uo S.v lev1) (hc' : c' ∈ W.Uo S.v lev1)
    {x y : Kv S.v × Kv S.v} (h : pt (L := L) e c x = pt e c' y) : Dp2 (3 * e) (y - x) := by
  have : (rep e c x)⁻¹ * rep e c' y ∈ L.stab := by
    rw [← L.smul_i₀_eq_iff, mul_smul, inv_smul_eq_iff]; exact h.symm
  have e1 : (rep e c x)⁻¹ * rep e c' y =
      c⁻¹ * c' * S.inc (un ((pp S.v (3 * e))⁻¹ • (y - x))) := ext' (S := S)
    (by rw [← conj_un_bb]; simp [cmp_rep e (cmp_of_Uo hc), cmp_rep e (cmp_of_Uo hc'),
      cmp_of_Uo hc, cmp_of_Uo hc', S.cmp_inc])
    (by simp [out_rep, S.out_inc])
  rw [e1] at this
  exact (dp2_inv_smul_iff (n := 0)).1 (D.dp_of_mem (cmp_of_Uo (mul_mem (inv_mem hc) hc')) this)

theorem pt_eq {e : ℕ} (c : W.X.A) {x y : Kv S.v × Kv S.v} (h : Dp2 (3 * e) (y - x)) :
    pt (L := L) e c x = pt e c y := by
  have : (rep e c x)⁻¹ * rep e c y ∈ L.stab := by
    rw [rep, rep, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, conj_un_bb]
    exact D.hK _ (un_mem_Cg.2 ((dp2_inv_smul_iff (n := 0)).2 h))
  rw [← L.smul_i₀_eq_iff, mul_smul, inv_smul_eq_iff] at this
  exact this.symm

theorem smul_pt (e : ℕ) {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1) {τ : Tor S.v}
    (hg : S.cmp g = Tor.emb S.v τ) (x : Xi S.v.prime (3 * e)) :
    g • pt (L := L) e c (liftX x) = pt e (S.out g * c) (liftX (Tor.rr S.v _ τ * x)) := by
  have e1 : g * rep e c (liftX x) =
      rep e (S.out g * c) (sc τ.r (liftX x)) * S.inc (Tor.emb S.v τ) := ext' (S := S)
    (by rw [map_mul, map_mul, cmp_rep e (cmp_of_Uo hc), cmp_rep e (by simp [S.cmp_out,
      cmp_of_Uo hc]), hg, S.cmp_inc, tor_mul_un_bb])
    (by simp [out_rep, S.out_inc, S.out_out])
  have h0 := D.pt_eq (e := e) (S.out g * c) (x := sc τ.r (liftX x))
    (y := liftX (Tor.rr S.v (3 * e) τ * x)) ⟨(liftX_mul τ x).1.symm, (liftX_mul τ x).2.symm⟩
  rw [← h0, pt, pt, ← mul_smul, e1, mul_smul,
    (L.smul_i₀_eq_iff _).2 (D.hK _ τ.emb_mem)]

theorem smul_pt_sw (e : ℕ) {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1) (hg : S.cmp g = sw)
    (x : Xi S.v.prime (3 * e)) :
    g • pt (L := L) e c (liftX x) = pt e (S.out g * c) (liftX (swap (-1) x)) := by
  have e1 : g * rep e c (liftX x) =
      rep e (S.out g * c) (swp (liftX x)) * S.inc sw := ext' (S := S)
    (by rw [map_mul, map_mul, cmp_rep e (cmp_of_Uo hc), cmp_rep e (by simp [S.cmp_out,
      cmp_of_Uo hc]), hg, S.cmp_inc, sw_mul_un_bb])
    (by simp [out_rep, S.out_inc, S.out_out])
  have h0 := D.pt_eq (e := e) (S.out g * c) (x := swp (liftX x))
    (y := liftX (swap (-1) x)) ⟨(liftX_swap x).1.symm, (liftX_swap x).2.symm⟩
  rw [← h0, pt, pt, ← mul_smul, e1, mul_smul,
    (L.smul_i₀_eq_iff _).2 (D.hK _ sw_mem_Cg0)]

theorem inner_conj {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1) (ho : S.out g ∈ W.Uo S.v D.n) :
    c⁻¹ * S.out g * c ∈ L.innerAt L.i₀ := D.hout _
    ⟨W.conj_mem_K' (W.mem_Uo.1 hc).1 (W.mem_Uo.1 ho).1,
      by simp [(W.mem_Uo.1 hc).2, W.comp_out]⟩

theorem smul_pt' (e : ℕ) {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1) {τ : Tor S.v}
    (hg : S.cmp g = Tor.emb S.v τ) (ho : S.out g ∈ W.Uo S.v D.n) (x : Xi S.v.prime (3 * e)) :
    g • pt (L := L) e c (liftX x) = pt e c (liftX (Tor.rr S.v _ τ * x)) := by
  rw [D.smul_pt e hc hg, pt, pt]
  set z := liftX (Tor.rr S.v (3 * e) τ * x)
  have e1 : rep e (S.out g * c) z = rep e c z * (c⁻¹ * S.out g * c) := ext' (S := S)
    (by simp [rep, S.cmp_out, cmp_of_Uo hc]) (by simp [out_rep, S.out_out]; group)
  rw [e1, mul_smul, fix_of_innerAt (D.inner_conj hc ho)]

/-- Inner holonomy. -/
theorem inner_pt {e : ℕ} (he : D.a ≤ 3 * e) {c g : W.X.A} (hc : c ∈ W.Uo S.v lev1)
    {τ : Tor S.v} (hg : S.cmp g = Tor.emb S.v τ) (ho : S.out g ∈ W.Uo S.v D.n)
    (hτ : Tor.emb S.v τ ∈ Cg S.v (3 * e)) (x : Xi S.v.prime (3 * e)) :
    g ∈ L.innerAt (pt e c (liftX x)) := by
  have h1 : Tor.rr S.v (3 * e) τ = 1 := by
    rw [Tor.rr_apply, (Tor.rd_eq_one_iff _ _).2 hτ]; simp [ratio]
  have h2 : Dp2 0 ((pp S.v (3 * e))⁻¹ • (sc τ.r (liftX x) - liftX x)) := by
    have := liftX_mul τ x
    rw [h1, one_mul] at this
    exact (dp2_inv_smul_iff (n := 0)).2 this
  obtain ⟨w, hw, hw'⟩ := un_eq_pow D.hN h2
  have h3 : S.inc (un ((pp S.v (3 * e))⁻¹ • (sc τ.r (liftX x) - liftX x))) ∈ L.innerAt L.i₀ := by
    rw [hw', map_pow]
    exact pow_mem_innerAt ((L.smul_i₀_eq_iff _).2 (D.hK _ (un_mem_Cg.2 hw)))
  have h5 := conj_mem_innerAt (rep e c (liftX x))
    (mul_mem (D.inner_conj hc ho) (mul_mem h3 (D.ha _ (Cg_anti he hτ))))
  have e1 : rep e c (liftX x) * (c⁻¹ * S.out g * c *
      (S.inc (un ((pp S.v (3 * e))⁻¹ • (sc τ.r (liftX x) - liftX x))) *
        S.inc (Tor.emb S.v τ))) * (rep e c (liftX x))⁻¹ = g := ext' (S := S)
    (by rw [← map_mul S.inc, ← conj_tor_bb]
        simp [cmp_rep e (cmp_of_Uo hc), S.cmp_out, cmp_of_Uo hc, S.cmp_inc, hg, mul_assoc])
    (by simp [out_rep, S.out_inc, S.out_out]; group)
  rwa [e1] at h5

/-! ## The window -/

omit D in
variable (S L) in
/-- The window `K bb^e i₀`. -/
def orb (e : ℕ) : SubMulAction W.K1 L.Idx where
  carrier := {i | ∃ k ∈ W.K1, k • S.inc (bb S.v e) • L.i₀ = i}
  smul_mem' k := by
    rintro _ ⟨k', hk', rfl⟩
    exact ⟨k * k', mul_mem k.2 hk', mul_smul _ _ _⟩

omit D in
theorem pt_mem_orb (e : ℕ) {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) (x : Xi S.v.prime (3 * e)) :
    pt (L := L) e c (liftX x) ∈ orb S L e :=
  ⟨c * S.inc (un (liftX x)), mul_mem (W.mem_Uo.1 hc).1 (S.inc_mem.2 (un_mem_Cg.2 (liftX_mem x))),
    by rw [pt, rep, map_mul, mul_smul, mul_smul, mul_smul]⟩

theorem inner_orb {e : ℕ} {g : W.X.A} (hg : g ∈ S.Vk (D.a + 3 * e) D.n) {i : L.Idx}
    (hi : i ∈ orb S L e) : g ∈ L.innerAt i := by
  obtain ⟨k, hk, rfl⟩ := hi
  have hg' : k⁻¹ * g * k ∈ S.Vk (D.a + 3 * e) D.n := by
    simpa using S.conj_mem_Vk (inv_mem hk) hg
  have h1 : S.out (k⁻¹ * g * k) ∈ L.innerAt L.i₀ := D.hout _ ⟨hg'.2, W.comp_out _ _⟩
  have h2 := D.ha _ (conj_bb_inv_mem_Cg hg'.1)
  have h3 := conj_mem_innerAt (k * S.inc (bb S.v e)) (mul_mem h2 h1)
  have e1 : k * S.inc (bb S.v e) * (S.inc ((bb S.v e)⁻¹ * S.cmp (k⁻¹ * g * k) * bb S.v e) *
      S.out (k⁻¹ * g * k)) * (k * S.inc (bb S.v e))⁻¹ = g := ext' (S := S)
    (by simp [S.cmp_out, S.cmp_inc, mul_assoc]) (by simp [S.out_inc, S.out_out]; group)
  rwa [e1, mul_smul] at h3

/-- The family of factors. -/
def fam (_D : NSite S L) (e : ℕ)
 : Fam L W.Δ (orb S L e) where
  pt := Function.Embedding.subtype _
  perm := (MulAction.toPermHom W.K1 (orb S L e)).comp (W.X.θ.subgroupComap W.K1)
  equi _ _ := rfl
  le := W.C_le_Δ

theorem finite_orb {e : ℕ} {T : Finset W.Δ}
    (hT : ∀ g : W.Δ, ∃ c ∈ T, W.X.θ (c⁻¹ * g : W.Δ) ∈ S.Vk (D.a + 3 * e) D.n) :
    Finite (orb S L e) ∧ Nat.card (orb S L e) ≤ T.card := by
  have hmem : ∀ k : W.X.A, k ∈ W.K1 → k • S.inc (bb S.v e) • L.i₀ ∈ orb S L e :=
    fun k hk => ⟨k, hk, rfl⟩
  let f : T → orb S L e := fun c => ⟨_, hmem _ c.1.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, k, hk, rfl⟩
    obtain ⟨c, hc, hc'⟩ := hT (W.lift ⟨k, hk⟩)
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    have := fix_of_innerAt (D.inner_orb hc' (hmem 1 (one_mem _)))
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, W.θ_lift, one_smul, mul_smul,
      inv_smul_eq_iff] at this
    exact this.symm
  exact ⟨Finite.of_surjective f hf, (Nat.card_le_card_of_surjective f hf).trans_eq
    (Nat.card_eq_finsetCard T)⟩

/-- The embedding of `Ξ`. -/
def emb (e : ℕ) {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) : Xi S.v.prime (3 * e) ↪ orb S L e :=
  ⟨fun x => ⟨_, pt_mem_orb e hc x⟩, fun _ _ h =>
    ((liftX_eq_iff _ _).1 (D.dp_of_pt_eq hc hc (congrArg Subtype.val h))).symm⟩

theorem perm_emb {e : ℕ} {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) {g : W.Δ} {τ : Tor S.v}
    (hg : S.cmp (W.X.θ g) = Tor.emb S.v τ) (ho : S.out (W.X.θ g) ∈ W.Uo S.v D.n)
    (x : Xi S.v.prime (3 * e)) :
    (D.fam e).perm g (D.emb e hc x) = D.emb e hc (Tor.rr S.v _ τ * x) :=
  Subtype.ext (D.smul_pt' e hc hg ho x)

/-- The label of a point: the point of `Ξ` above which it lies, if any. -/
def lab (e : ℕ) (i : orb S L e) : Xi S.v.prime (3 * e) :=
  pick fun z => ∃ c ∈ W.Uo S.v lev1, (i : L.Idx) = pt (S := S) e c (liftX z)

theorem lab_eq {e : ℕ} {i : orb S L e} {c : W.X.A} (hc : c ∈ W.Uo S.v lev1)
    {z : Xi S.v.prime (3 * e)} (h : (i : L.Idx) = pt (S := S) e c (liftX z)) : lab e i = z :=
  pick_eq (P := fun z : Xi S.v.prime (3 * e) =>
      ∃ c ∈ W.Uo S.v lev1, (i : L.Idx) = pt (S := S) e c (liftX z)) ⟨c, hc, h⟩
    fun z' ⟨c', hc', h'⟩ => (liftX_eq_iff z' z).1 (D.dp_of_pt_eq hc hc' (h.symm.trans h'))

theorem bound {e : ℕ} (he : D.a ≤ 3 * e) (hk : S.d.k0 < 3 * e) [Fintype (orb S L e)]
    [DecidableEq (orb S L e)] {lv : ℕ} (hlv : lv ≤ 3 * e) {x₀ cc y : W.Δ} {τ σ : Tor S.v}
    (hP : GPair S.d.k0 lv τ σ)
    (hx : S.cmp (W.X.θ ((cm x₀ cc : W.Δ) : W.X.E)) = Tor.emb S.v τ)
    (hy : S.cmp (W.X.θ y) = Tor.emb S.v σ) (hcc : S.cmp (W.X.θ cc) = sw)
    (ho : S.out (W.X.θ ((cm x₀ cc : W.Δ) : W.X.E)) ∈ W.Uo S.v D.n) :
    (Nat.card (commSet (QuotientGroup.mk' (D.fam e).B) ((D.fam e).pr cc)
      (QuotientGroup.mk' _ ((D.fam e).pr x₀)) (QuotientGroup.mk' _ ((D.fam e).pr y))) : ℝ) ≤
      Real.exp (-(-Real.log (rho Φ) / (32 : ℕ)) * (S.v.prime ^ (3 * e) : ℕ)) *
        Nat.card (D.fam e).B := by
  rw [(D.fam e).card_B]
  obtain ⟨F, hF, hFc⟩ := hP.fam hk hlv
  set x := cm x₀ cc with hxdef
  have h1 : (1 : W.X.A) ∈ W.Uo S.v lev1 := one_mem _
  have h2 : S.out (W.X.θ y) ∈ W.Uo S.v lev1 := W.out_mem_Uo y.2
  have h3 : S.cmp (W.X.θ ((cc⁻¹ : W.Δ) : W.X.E)) = sw := by
    rw [Subgroup.coe_inv, map_inv, map_inv, hcc, sw_inv]
  have h4 : S.out (W.X.θ ((cc⁻¹ : W.Δ) : W.X.E)) ∈ W.Uo S.v lev1 := W.out_mem_Uo (cc⁻¹).2
  have hy' : ∀ z, (D.fam e).mono.perm ((D.fam e).pr y) (D.emb e h1 z) =
      D.emb e h2 (Tor.rr S.v _ σ * z) := fun z => Subtype.ext (by
    have := D.smul_pt e h1 hy z
    rwa [mul_one] at this)
  have hlabc : ∀ {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) z,
      lab e ((D.fam e).mono.perm ((D.fam e).pr cc)⁻¹ (D.emb e hc z)) = swap (-1) z :=
    fun {c} hc z => by
      rw [← map_inv]
      exact D.lab_eq (mul_mem h4 hc) (D.smul_pt_sw e hc h3 z)
  have hin : ∀ {c : W.X.A} (hc : c ∈ W.Uo S.v lev1) (z : Xi S.v.prime (3 * e)),
      ∃ b, (D.fam e).mono.α ((D.fam e).pr x ^ orderOf (Tor.rr S.v (3 * e) τ)) (D.emb e hc z) =
        conj b := fun {c} hc z => by
    rw [← map_pow, hP.orderOf_rr hk]
    refine exists_aut_of_innerAt (g := ((x ^ S.v.prime ^ (3 * e - S.d.k0) : W.Δ) : W.X.E))
      (D.inner_pt he hc (τ := τ ^ S.v.prime ^ (3 * e - S.d.k0)) ?_ ?_ ?_ z)
    · rw [Subgroup.coe_pow, map_pow, map_pow, hx, map_pow]
    · rw [Subgroup.coe_pow, map_pow, map_pow]; exact pow_mem ho _
    · rw [map_pow]; exact hP.pow_mem hk
  have ecm : cm ((D.fam e).pr x₀) ((D.fam e).pr cc) = (D.fam e).pr x := (map_cm _ _ _).symm
  have ha : ∀ z, (D.fam e).mono.perm (cm ((D.fam e).pr x₀) ((D.fam e).pr cc)) (D.emb e h1 z) =
      D.emb e h1 (Tor.rr S.v _ τ * z) := fun z => by rw [ecm]; exact D.perm_emb h1 hx ho z
  have ha' : ∀ z, (D.fam e).mono.perm (cm ((D.fam e).pr x₀) ((D.fam e).pr cc))
      ((D.fam e).mono.perm ((D.fam e).pr y) (D.emb e h1 z)) =
      (D.fam e).mono.perm ((D.fam e).pr y) (D.emb e h1 (Tor.rr S.v _ τ * z)) := fun z => by
    rw [ecm, hy', hy', mul_left_comm]; exact D.perm_emb h2 hx ho _
  have hl1 : ∀ z, lab e ((D.fam e).mono.perm ((D.fam e).pr y) (D.emb e h1 z)) =
      Tor.rr S.v _ σ * z := fun z => by rw [hy']; exact D.lab_eq h2 rfl
  have hc1 : ∀ z, lab e ((D.fam e).mono.perm ((D.fam e).pr cc)⁻¹
      ((D.fam e).mono.perm ((D.fam e).pr y) (D.emb e h1 z))) =
      swap (-1) (Tor.rr S.v _ σ * z) := fun z => by rw [hy']; exact hlabc h2 _
  have hinn : ∀ z, (∃ d, (D.fam e).mono.α (cm ((D.fam e).pr x₀) ((D.fam e).pr cc) ^
      orderOf (Tor.rr S.v (3 * e) τ)) (D.emb e h1 z) = conj d) ∧
      ∃ d, (D.fam e).mono.α (cm ((D.fam e).pr x₀) ((D.fam e).pr cc) ^
      orderOf (Tor.rr S.v (3 * e) τ))
        ((D.fam e).mono.perm ((D.fam e).pr y) (D.emb e h1 z)) = conj d := fun z => by
    rw [ecm, hy']; exact ⟨hin h1 z, hin h2 _⟩
  have key := (D.fam e).mono.card_commSet_le_of_quad (D.fam e).range_mono
    (conj_inj L.nonabelian) ((D.fam e).pr x₀) ((D.fam e).pr cc) ((D.fam e).pr y) hF
    (fun _ _ => hP.cyc_swap) (D.emb e h1) (lab e) ha ha' (fun z => D.lab_eq h1 rfl) hl1
    (hlabc h1) hc1 hinn
  exact key.trans (mul_le_mul_of_nonneg_right
    (pow_le_exp (rho_pos Φ) (rho_le_one Φ) (by norm_num) hFc) (Nat.cast_nonneg _))

/-- The nonabelian windows at one place. -/
theorem windows : Windows S.v.prime Z.c S.d.Good := by
  classical
  obtain ⟨c₀, hc₀⟩ := S.exists_cover_Δ D.n
  have hr0 := rho_pos Φ
  have hr1 := rho_lt_one Φ
  have hlog : Real.log (rho Φ) < 0 := Real.log_neg hr0 hr1
  refine windows_of (prime_prime S.v).two_le c₀ D.a (D.a + S.d.k0 + 1) (Fintype.card Φ)
    (c := -Real.log (rho Φ) / (32 : ℕ)) (div_pos (by linarith) (by norm_num)) fun e he => ?_
  obtain ⟨T, hT, hT'⟩ := hc₀ (D.a + 3 * e)
  obtain ⟨hfin, hcard⟩ := D.finite_orb hT'
  have : Fintype (orb S L e) := Fintype.ofFinite _
  set F := D.fam e
  have hk : S.d.k0 < 3 * e := by omega
  refine ⟨Site.win F.pr F.pr_surj (F.isOpen_ker D.hL) (fun g hg => F.pr_eq_one.2 hg) F.B,
    Site.win_surj _ _ _ _ _, (S.card_quot_le F.pr F.pr_surj F.B hT' fun g hg =>
      F.pr_mem_B.2 (F.mem_inn.2 fun i => D.inner_orb hg i.2)).trans hT, ?_, fun lv hlv => ?_⟩
  · rw [Site.win_ker, F.card_B, Nat.card_fun, Nat.card_eq_fintype_card (α := Φ)]
    exact Nat.pow_le_pow_right Fintype.card_pos (hcard.trans hT)
  · refine S.catches _ _ _ _ _ (fun w _ => fac_le_of_dvd S.d.mfix_pos D.hn _)
      fun x cc y τ σ hP _ hx hy hcc ho => ?_
    have := D.bound (by omega) hk hlv hP hx hy hcc ho
    rwa [Nat.cast_pow, pow_mul] at this

end NSite

end

end LayerLib.NL
