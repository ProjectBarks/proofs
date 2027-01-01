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

public import FunctionFieldKernel.Algebra.Level

/-!
# The index of `Γ(lev)` is at most `Nm(lev)⁴`
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

set_option linter.unusedSectionVars false

noncomputable section

namespace KernelCore.Algebra

open IsDedekindDomain HeightOneSpectrum NumberField Submodule

variable {Fc : Type} [Field Fc] [FFld Fc] {a b : Fc}

/-- The index `[L : M]` of additive groups (`0` if infinite). -/
abbrev idx {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (N L : Submodule R M) : ℕ :=
  N.toAddSubgroup.relIndex L.toAddSubgroup

section Generic
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Comparing indices along a homomorphism that is onto modulo `M`. -/
theorem relIndex_eq_of_hom (f : A →+ B) {P N : AddSubgroup A} {M L : AddSubgroup B}
    (hN : ∀ x ∈ N, f x ∈ L) (hP : ∀ x ∈ N, f x ∈ M ↔ x ∈ P)
    (hL : ∀ y ∈ L, ∃ x ∈ N, f x - y ∈ M) : M.relIndex L = P.relIndex N := by
  have e1 : P ⊓ N = M.comap f ⊓ N := by
    ext x; exact and_congr_left fun hx => (hP x hx).symm
  have e2 : N.map f ⊔ M = L ⊔ M := by
    refine le_antisymm (sup_le_sup_right ?_ _) (sup_le (fun y hy => ?_) le_sup_right)
    · rintro _ ⟨x, hx, rfl⟩; exact hN x hx
    · obtain ⟨x, hx, h⟩ := hL y hy
      have h1 : f x ∈ N.map f ⊔ M := AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem f hx)
      have h2 : f x - y ∈ N.map f ⊔ M := AddSubgroup.mem_sup_right h
      simpa using sub_mem h1 h2
  rw [← AddSubgroup.relIndex_sup_right L M, ← e2, AddSubgroup.relIndex_sup_right,
    ← AddSubgroup.relIndex_comap, ← AddSubgroup.inf_relIndex_right P,
    e1, AddSubgroup.inf_relIndex_right]

/-- A map into an additive group that separates cosets bounds the index. -/
theorem index_le_of_sep {G : Type} [Group G] {H : Subgroup G} {M L : AddSubgroup B}
    (hM : M.relIndex L ≠ 0) (f : G → L)
    (hf : ∀ g h : G, (f h : B) - f g ∈ M → g⁻¹ * h ∈ H) :
    H.index ≠ 0 ∧ H.index ≤ M.relIndex L := by
  have : Finite (L ⧸ M.addSubgroupOf L) := Nat.finite_of_card_ne_zero hM
  let F : G ⧸ H → L ⧸ M.addSubgroupOf L := fun q => (f q.out : L ⧸ M.addSubgroupOf L)
  have hF : Function.Injective F := by
    intro q r hqr
    rw [← q.out_eq', ← r.out_eq']
    refine QuotientGroup.eq.2 (hf _ _ ?_)
    · have := QuotientAddGroup.eq.1 hqr
      rw [AddSubgroup.mem_addSubgroupOf] at this
      simpa [sub_eq_neg_add] using this
  have := Finite.of_injective F hF
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective F hF⟩

theorem idx_scale {R F : Type} [CommRing R] [Field F] [Algebra R F] {a b : F} {c : F}
    (hc : c ≠ 0) (N L : Submodule R (Q F a b)) : idx (scale c N) (scale c L) = idx N L :=
  AddSubgroup.relIndex_map_map_of_injective (f := (smulLin (R := R) (a := a) (b := b) c).toAddMonoidHom)
    N.toAddSubgroup L.toAddSubgroup fun _ _ h => smul_right_injective (Q F a b) hc h

theorem idx_mul {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {N P L : Submodule R M}
    (h1 : N ≤ P) (h2 : P ≤ L) : idx N P * idx P L = idx N L :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2

/-- Commensurable lattices have the same index over their multiples. -/
theorem idx_scale_eq {R F : Type} [CommRing R] [Field F] [Algebra R F] {a b : F} {c : F}
    (hc : c ≠ 0) {N L : Submodule R (Q F a b)} (hN : scale c N ≤ N) (hL : scale c L ≤ L)
    (h : N ≤ L) (h0 : idx N L ≠ 0) : idx (scale c L) L = idx (scale c N) N := by
  have h1 := idx_mul (scale_mono c h) hL
  have h2 := idx_mul hN h
  rw [idx_scale hc] at h1
  rw [← h2, mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) h1

end Generic

/-- `q_v = Nm(v)`. -/
abbrev qv (v : FP Fc) : ℕ := Ideal.absNorm v.asIdeal

theorem qv_pos (v : FP Fc) : 0 < qv v := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)

section Local
variable {v : FP Fc} {c d : Kv v} {L : Submodule (Ov v) (Q (Kv v) c d)}

/-- Integral coordinates. -/
def intCoord (v : FP Fc) (c d : Kv v) : (Fin 4 → (OInt Fc)) →+ Q (Kv v) c d where
  toFun r := ofCoord fun i => emb v (r i : Fc)
  map_zero' := ext_coord fun i => by simp
  map_add' r s := ext_coord fun i => by simp

theorem coord_intCoord (r : Fin 4 → (OInt Fc)) (i : Fin 4) :
    coord (intCoord v c d r) i = emb v (r i : Fc) := coord_ofCoord _ _

theorem idx_deep_std (n : ℕ) :
    idx (deep n (std (Ov v) c d)) (std (Ov v) c d) = qv v ^ (4 * n) := by
  have hmem : ∀ x : Q (Kv v) c d, x ∈ deep n (std (Ov v) c d) ↔ Bd (‖pi v‖ ^ n) x := fun x => by
    rw [mem_scale_std (pi_pow_ne v n), norm_pow]
  rw [idx, relIndex_eq_of_hom (intCoord v c d) (N := ⊤)
    (P := AddSubgroup.pi Set.univ fun _ => (v.asIdeal ^ n).toAddSubgroup)]
  · rw [AddSubgroup.relIndex_top_right, AddSubgroup.index_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Ideal.absNorm_eq_index, map_pow, ← pow_mul, mul_comm]
  · intro r _; exact mem_std_ov.2 fun i => by rw [coord_intCoord]; exact norm_int_le v _
  · intro r _
    change _ ∈ deep n _ ↔ _
    rw [hmem, AddSubgroup.mem_pi]
    exact forall_congr' fun i => by
      rw [coord_intCoord, norm_int_le_pi_pow_iff]; exact ⟨fun h _ => h, fun h => h trivial⟩
  · intro y hy
    choose r hr using fun i => exists_int_near (mem_std_ov.1 hy i) (pow_pos (norm_pi_pos v) n)
    exact ⟨r, trivial, (hmem _).2 fun i => by rw [coord_sub, coord_intCoord]; exact hr i⟩

/-- `|L / ϖⁿ L| = q_v^(4n)` for every local lattice `L`. -/
theorem idx_deep (hL : IsLat L) (n : ℕ) : idx (deep n L) L = qv v ^ (4 * n) := by
  set F := std (Ov v) c d
  have hF : IsLat F := isLat_std
  obtain ⟨k, hk⟩ := exists_deep_le hL hF
  obtain ⟨m, hm⟩ := exists_deep_le hF (hL.scaled (pi_pow_ne v k))
  have hk : scale (pi v ^ k) L ≤ F := hk
  have hm : scale (pi v ^ m) F ≤ scale (pi v ^ k) L := hm
  have h0 : idx (scale (pi v ^ m) F) (scale (pi v ^ k) L) ≠ 0 := fun h => by
    have := AddSubgroup.relIndex_eq_zero_of_le_right
      (H := (scale (pi v ^ m) F).toAddSubgroup) (L := F.toAddSubgroup) hk h
    change idx (deep m F) F = 0 at this
    rw [idx_deep_std] at this
    exact pow_ne_zero _ (qv_pos v).ne' this
  have key : ∀ (j : ℕ) (M : Submodule (Ov v) (Q (Kv v) c d)),
      idx (scale (pi v ^ n) (scale (pi v ^ j) M)) (scale (pi v ^ j) M) = idx (deep n M) M :=
    fun j M => by
      rw [scale_scale, mul_comm, ← scale_scale]; exact idx_scale (pi_pow_ne v j) _ _
  rw [← idx_deep_std (c := c) (d := d) n, ← key k L, ← key m F]
  exact idx_scale_eq (pi_pow_ne v n) (deep_le n) (deep_le n) hm h0

theorem idx_deep_ne (hL : IsLat L) (n : ℕ) : idx (deep n L) L ≠ 0 := by
  rw [idx_deep hL]; exact pow_ne_zero _ (qv_pos v).ne'

/-- `[K_v : K_v(n)] ≤ q_v^(4n)`. -/
theorem relIndex_Kc (hL : IsOrder L) (n : ℕ) :
    (Kc hL n).relIndex (Kc hL 0) ≠ 0 ∧ (Kc hL n).relIndex (Kc hL 0) ≤ qv v ^ (4 * n) := by
  rw [← idx_deep hL.toIsLat n]
  refine index_le_of_sep (idx_deep_ne hL.toIsLat n)
    (fun g => ⟨g.1.val, mem_Kc_zero.1 g.2⟩) fun g h hd => ?_
  rw [Subgroup.mem_subgroupOf]
  change star g.1.val * h.1.val - 1 ∈ deep n L
  have e : star g.1.val * g.1.val = 1 := by rw [star_mul_self', g.1.norm_eq, sc_one]
  rw [← e, ← mul_sub]
  exact mul_mem_deep hL (hL.lstar (mem_Kc_zero.1 g.2)) hd

end Local

/-! ### Global lattices -/

theorem expo_of_ne {v w : FP Fc} (h : w ≠ v) (n : ℕ) : expo w (v.asIdeal ^ n) = 0 :=
  (expo_eq_zero_iff w (pow_ne_zero n v.ne_bot)).2 fun hle =>
    h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (w.isPrime.le_of_pow_le hle)).symm)

theorem idx_ismul_pow {L : GMod a b} (hL : IsLat L) (v : FP Fc) (n : ℕ) :
    idx (v.asIdeal ^ n • L) L = qv v ^ (4 * n) := by
  have hI : v.asIdeal ^ n ≠ ⊥ := pow_ne_zero n v.ne_bot
  have hc : comp v (v.asIdeal ^ n • L) = deep n (comp v L) := by rw [comp_ismul v hI, expo_pow]
  rw [← idx_deep (hL.isLat_comp v) n, ← hc]
  refine (relIndex_eq_of_hom (qemb v).toAddMonoidHom (fun x hx => mem_comp (v := v) (L := L) hx)
    (fun x hx => ⟨fun h => (mem_iff_comp (hL.ismul hI)).2 fun w => ?_, fun h => mem_comp h⟩)
    fun y hy => exists_approx_mod ((hL.ismul hI).isLat_comp v) hy).symm
  by_cases hw : w = v
  · subst hw; exact h
  · rw [comp_ismul w hI, expo_of_ne hw, deep_zero]; exact mem_comp hx

/-- `|L / I L| = Nm(I)⁴` for every global lattice `L`. -/
theorem idx_ismul {L : GMod a b} (hL : IsLat L) {I : Ideal (OInt Fc)} (hI : I ≠ ⊥) :
    idx (I • L) L = Ideal.absNorm I ^ 4 := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff.1 hx, Ideal.absNorm_top, one_pow, ← Ideal.one_eq_top, one_smul]
    exact AddSubgroup.relIndex_self _
  | h₃ x p hx hp ih =>
    let v : FP Fc := ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    have h := idx_ismul_pow (hL.ismul hx) v 1
    rw [pow_one, mul_one] at h
    rw [show (p * x) • L = p • x • L from SemigroupAction.mul_smul p x L,
      ← idx_mul smul_le_right smul_le_right, h, ih hx, map_mul, mul_pow]

/-! ### Congruence subgroups -/

/-- `O_W / I O_W = O / I O` when `I` is prime to `W`. -/
theorem exists_rep {W : Set (FP Fc)} {L : GMod a b} (l : Level W) {x : Q Fc a b}
    (hx : InOS L W x) : ∃ y ∈ L, InIOS L W l.1 (x - y) := by
  obtain ⟨s, hs, hx⟩ := hx
  have htop : Ideal.span {s} ⊔ l.1 = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let v : FP Fc := ⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM
      (OInt.not_isField Fc)⟩
    exact l.2.2 v (hs.2 v (hle (mem_sup_left (mem_span_singleton_self s)))) (le_sup_right.trans hle)
  obtain ⟨u, hu, i, hi, e⟩ := mem_sup.1 (htop ▸ mem_top : (1 : OInt Fc) ∈ Ideal.span {s} ⊔ l.1)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  refine ⟨t • s • x, smul_mem _ t hx, s, hs, ?_⟩
  have e' : x - t • s • x = i • x := by
    rw [sub_eq_iff_eq_add', ← mul_smul, ← add_smul, e, one_smul]
  rw [e', smul_comm]; exact smul_mem_smul hi hx

theorem inv_mul_mem_congW {W : Set (FP Fc)} {O : GMod a b} {hO : KernelCore.IsOrder O}
    {I : Ideal (OInt Fc)} {g h : gammaW hO W} (hd : InIOS O W I (h.1.val - g.1.val)) :
    g⁻¹ * h ∈ congW hO W I := by
  change InIOS O W I (star g.1.val * h.1.val - 1)
  have e : star g.1.val * g.1.val = 1 := by rw [star_mul_self', g.1.norm_eq, sc_one]
  rw [← e, ← mul_sub]
  exact g.2.2.mul_left hO hd

/-- `[Γ_W : Γ_W(lev)] ≤ Nm(lev)⁴`. -/
theorem index_congW {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) (l : Level W) :
    (congW hO W l.1).index ≠ 0 ∧ (congW hO W l.1).index ≤ Ideal.absNorm l.1 ^ 4 := by
  rw [← idx_ismul (isOrder_iff.1 hO).toIsLat l.2.1]
  have h0 : idx (l.1 • O) O ≠ 0 := by
    rw [idx_ismul (isOrder_iff.1 hO).toIsLat l.2.1]
    exact pow_ne_zero _ (mt Ideal.absNorm_eq_zero_iff.1 l.2.1)
  choose y hy hy' using fun g : gammaW hO W => exists_rep l g.2.1
  refine index_le_of_sep h0 (fun g => ⟨y g, hy g⟩) fun g h hd => inv_mul_mem_congW ?_
  have hd' : InIOS O W l.1 (y h - y g) := ⟨1, supp_one, by rwa [one_smul]⟩
  have := ((hy' h).add hd').add (hy' g).neg
  rwa [sub_add_sub_cancel, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at this

theorem inIOS_mul_right {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) {I : Ideal (OInt Fc)}
    {x y : Q Fc a b} (hx : InIOS O W I x) (hy : InOS O W y) : InIOS O W I (x * y) := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  refine ⟨s * t, hs.mul ht, ?_⟩
  rw [← smul_mul_smul_comm]
  generalize s • x = x' at hx
  generalize t • y = y' at hy
  refine smul_induction_on hx (fun r hr z hz => ?_) (fun z w hz hw => ?_)
  · rw [smul_mul_assoc]; exact smul_mem_smul hr (hO.mul_mem _ hz _ hy)
  · rw [add_mul]; exact add_mem hz hw

/-- `Γ_W(lev)` is normal in `Γ_W`. -/
theorem normal_congW {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) (I : Ideal (OInt Fc)) :
    (congW hO W I).Normal where
  conj_mem g hg k := by
    change InIOS O W I (k.1.val * g.1.val * star k.1.val - 1)
    have e : k.1.val * star k.1.val = 1 := by rw [mul_star_self, k.1.norm_eq, sc_one]
    rw [show k.1.val * g.1.val * star k.1.val - 1 = k.1.val * (g.1.val - 1) * star k.1.val by
      rw [mul_sub, sub_mul, mul_one, e]]
    exact inIOS_mul_right hO (k.2.1.mul_left hO hg) k.2.2

theorem congW_mono {W : Set (FP Fc)} {O : GMod a b} (hO : KernelCore.IsOrder O) {I J : Ideal (OInt Fc)}
    (h : I ≤ J) : congW hO W I ≤ congW hO W J :=
  fun _ ⟨s, hs, hx⟩ => ⟨s, hs, smul_mono_left h hx⟩

end KernelCore.Algebra

end
