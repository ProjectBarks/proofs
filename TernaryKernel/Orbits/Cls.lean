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

public import TernaryKernel.Orbits.Kap

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open TernaryKernel WithZero
open scoped Matrix

namespace OrbitLib

open CoreLib

noncomputable section

/-! # Gluing the vectors `z` and `z'` -/

variable {Z : Setup}

/-- The data of one member of the family. -/
structure Mem (d : Datum Z) where
  J : ℕ
  M : ℕ
  ζ : Z.K
  M_ne : M ≠ 0
  ok : MOk d M
  np : ¬ Z.p.prime ∣ M
  int : GI Z ζ
  norm : sig d J ^ 2 * Z.b₁ * (NN Z M : ℚ) = 1 - nq ζ

variable {d : Datum Z}

/-- A fixed model at every good place. -/
def mod2 {w : Place} (h : Z.GoodPl w) : Mod2 w Z.δ Z.b₁ Z.b₂ :=
  (exists_mod2 (good_facts h).1 (good_facts h).2.1 (good_facts h).2.2.1 (good_facts h).2.2.2).some

theorem mi_mk {w : Place} {a b c e : Kv w} (ha : I0 a) (hb : I0 b) (hc : I0 c) (he : I0 e) :
    MI !![a, b; c, e] := mi_iff.2 ⟨ha, hb, hc, he⟩

theorem entry01 {R : Type} [CommRing R] (c n a b : R) :
    (c • ((!![n, a; 0, 1] : M2 R).adjugate * !![n, b; 0, 1])) 0 1 = c * (b - a) := by
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem nd_dl {w : Place} {z : DZ Z} {n : ℕ} (h : nd z = n) : nd (dl w z) = n := by
  rw [nd_mapD, h, map_natCast]

/-- Gluing with a target at every place. -/
theorem exists_glue' {n : ℕ} (hn : n ≠ 0) {z₀ : DZ Z} (hz₀ : nd z₀ = n) (T : Finset Place)
    (t : ∀ w : Place, DZv Z w) (ht : ∀ w, w ≠ Z.p → nd (t w) = n) :
    ∃ z : DZ Z, nd z = n ∧ ∀ w, w ≠ Z.p →
      ∃ k, DI k ∧ nd k = 1 ∧ dl w z = (open Classical in if w ∈ T then t w else dl w z₀) * k := by
  classical
  obtain ⟨z, hz, h1, h2⟩ := exists_glue Z (M := n) (Nat.cast_ne_zero.2 hn) hz₀ (T.erase Z.p) t
    fun w hw => by rw [ht w (Finset.ne_of_mem_erase hw), Rat.cast_natCast]
  refine ⟨z, hz, fun w hw => ?_⟩
  split_ifs with h
  · exact h1 w (Finset.mem_erase.2 ⟨hw, h⟩) hw
  · exact h2 w (fun h' => h (Finset.mem_of_mem_erase h')) hw

namespace Mem

variable (X : Mem d)

theorem N_ne : NN Z X.M ≠ 0 := mul_ne_zero (bp_ne Z) X.M_ne

theorem N_ne' : (NN Z X.M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.N_ne

theorem u0_N {w : Place} (hw : w ≠ Z.p) (h : ¬ w.prime ∣ X.M) : U0 (NN Z X.M : Kv w) := by
  rw [NN, Nat.cast_mul]; exact (u0_bp hw).mul (u0_nat h)

theorem good_of_fix {w : Place} (hw : w ≠ Z.p) (h : ¬ w.prime ∣ F1 d) : Z.GoodPl w :=
  ⟨hw, fun hb => h (dvd_F1_of_F0 d hw (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _))⟩

theorem norm_loc {w : Place} {z : DZ Z} (hz : nd z = NN Z X.M) :
    algebraMap ℚ (Kv w) (sig d X.J) ^ 2 * Z.b₁ * nd (dl w z) = 1 - nq (kl w X.ζ) := by
  have := congrArg (algebraMap ℚ (Kv w)) X.norm
  simp only [map_mul, map_pow, map_natCast, map_sub, map_one] at this
  rw [nd_dl hz, nq_mapQ, this]

theorem sig_ne_loc (w : Place) : algebraMap ℚ (Kv w) (sig d X.J) ^ 2 * (Z.b₁ : Kv w) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (sig_ne d _)))
    (Nat.cast_ne_zero.2 Z.pos.2.1.ne')

/-- The local target for `z` with index `l`. -/
def tgt (l : ℕ) (w : Place) : DZv Z w :=
  open Classical in
  if hw : w = Z.p then 1
  else if hf : w.prime ∣ F1 d then mkD (sc (X.ok.sqrt_fix hw hf).2.choose) 0
  else (mod2 (good_of_fix (d := d) hw hf)).e.symm !![(NN Z X.M : Kv w), l; 0, 1]

theorem tgt_spec (l : ℕ) {w : Place} (hw : w ≠ Z.p) : DI (X.tgt l w) ∧ nd (X.tgt l w) = NN Z X.M := by
  unfold tgt
  rw [dite_eq_right hw]
  split_ifs with hf
  · obtain ⟨hu, hs⟩ := X.ok.sqrt_fix hw hf
    have h := hs.choose_spec
    exact ⟨di_sc (u0_of_sq (by rw [h]; exact hu)).i0, by rw [nd_scD, sq, h]⟩
  · exact ⟨(Mod2.int _ _).2 (by rw [AlgEquiv.apply_symm_apply]; exact mi_mk (i0_nat _) (i0_nat _) i0_zero i0_one),
      by rw [Mod2.nd_symm, Matrix.det_fin_two_of]; ring⟩

theorem not_fix {w : Place} (h : w.prime ∣ X.M) : ¬ w.prime ∣ F1 d := fun hf =>
  X.ok.not_dvd' (prime_prime w) (dvd_mul_of_dvd_left hf _) h

theorem e_tgt (l : ℕ) {w : Place} (h : w.prime ∣ X.M) :
    (mod2 (X.ok.good X.np h)).e (X.tgt l w) = !![(NN Z X.M : Kv w), l; 0, 1] := by
  unfold tgt
  rw [dite_eq_right (X.ok.good X.np h).1, dite_eq_right (X.not_fix h), AlgEquiv.apply_symm_apply]

/-- `z` lies in the class with index `l`. -/
structure InCls (l : ℕ) (z : DZ Z) : Prop where
  norm : nd z = NN Z X.M
  int : ∀ w, w ≠ Z.p → DI (dl w z)
  cls : ∀ w, w.prime ∣ X.M → ∃ k, DI k ∧ nd k = 1 ∧ dl w z = X.tgt l w * k

theorem exists_cls {z₀ : DZ Z} (hz₀ : nd z₀ = NN Z X.M) (l : ℕ) : ∃ z, X.InCls l z := by
  classical
  obtain ⟨z, hz, h⟩ := exists_glue' X.N_ne hz₀
    ((finite_dvd X.M_ne).union (finite_not_di z₀)).toFinset (X.tgt l)
    fun w hw => (X.tgt_spec l hw).2
  refine ⟨z, hz, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨k, hk, -, e⟩ := h w hw
    rw [e]
    split_ifs with hT
    · exact (X.tgt_spec l hw).1.mul hk
    · exact (not_not.1 fun h' => hT ((Set.Finite.mem_toFinset _).2 (Or.inr h'))).mul hk
  · obtain ⟨k, hk, hk1, e⟩ := h w (X.ok.good X.np hw).1
    rw [ite_eq_left ((Set.Finite.mem_toFinset _).2 (Or.inl hw))] at e
    exact ⟨k, hk, hk1, e⟩

/-- Distinct indices give distinct classes. -/
theorem eq_of_cls {l l' : ℕ} (hl : l < X.M) (hl' : l' < X.M) {z z' : DZ Z} (hz : X.InCls l z)
    (hz' : X.InCls l' z')
    (h : ∀ w, w.prime ∣ X.M → DI ((NN Z X.M : Kv w)⁻¹ • (star (dl w z) * dl w z'))) : l = l' := by
  have hd : (X.M : ℤ) ∣ (l' : ℤ) - l := dvd_of_vdeep X.M_ne fun w hw => by
    obtain ⟨k, hk, hk1, e⟩ := hz.cls w hw
    obtain ⟨k', hk', hk1', e'⟩ := hz'.cls w hw
    have h1 := (hk.mul (h w hw)).mul hk'.star
    have e1 : k * ((NN Z X.M : Kv w)⁻¹ • (star (dl w z) * dl w z')) * star k' =
        (NN Z X.M : Kv w)⁻¹ • (star (X.tgt l w) * X.tgt l' w) := by
      rw [e, e', mul_smul_comm, smul_mul_assoc, star_mul]
      congr 1
      calc k * (star k * star (X.tgt l w) * (X.tgt l' w * k')) * star k'
          = (k * star k) * (star (X.tgt l w) * X.tgt l' w) * (k' * star k') := by
            simp only [mul_assoc]
        _ = _ := by rw [mul_starD, mul_starD, hk1, hk1', mkD_one, one_mul, mul_one]
    rw [e1] at h1
    set E := mod2 (X.ok.good X.np hw)
    have h2 := (E.int _).1 h1 0 1
    rw [map_smul, map_mul, E.e_star, X.e_tgt l hw, X.e_tgt l' hw] at h2
    have h3 : I0 ((NN Z X.M : Kv w)⁻¹ * ((l' : Kv w) - (l : Kv w))) := by
      rw [entry01] at h2; exact h2
    have hv : Valued.v (NN Z X.M : Kv w) = exp (-(X.M.factorization w.prime : ℤ)) := by
      rw [NN, Nat.cast_mul, map_mul, (u0_bp (X.ok.good X.np hw).1 :), one_mul,
        valued_natCast X.M_ne]
    have := (vdeep_mul_of_eq hv).2 h3
    rw [add_zero, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 X.N_ne)] at this
    push_cast; exact this
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The local target for `z'`. -/
theorem exists_tgt' {z : DZ Z} (hz : nd z = NN Z X.M) {w : Place} (hw : w ≠ Z.p)
    (hi : DI (dl w z)) :
    ∃ t : DZv Z w, nd t = NN Z X.M ∧ ∀ k, DI k → nd k = 1 →
      LDp 0 (cmp (algebraMap ℚ (Kv w) (sig d X.J)) (kl w X.ζ) (dl w z) (t * k)) := by
  have hn := nd_dl (w := w) hz
  by_cases hM : w.prime ∣ X.M
  · have hg := X.ok.good X.np hM
    obtain ⟨g2, gδ, g1, -⟩ := good_facts hg
    have h2 : U0 (2 : Kv w) := valued_two g2
    have hν : VDeep w 1 (1 - nq (cjQ (kl w X.ζ))) := by
      rw [nq_cj, ← X.norm_loc hz, hn, NN, Nat.cast_mul]
      exact VDeep.mul0 ((I0.pow (i0_sig d hw _) 2).mul (i0_nat _)) (VDeep.mul0 (i0_nat _)
        (VDeep.mono ((vdeep_natCast_iff (v := w) X.M 1).2 (by rwa [pow_one])) le_rfl))
    obtain ⟨γ, hγ, hγu, s1, s2⟩ := exists_gam h2 (u0_nat gδ) (X.int w hw).cj hν
    rw [nq_cj, ← X.norm_loc hz] at s1 s2
    let E := mod2 hg
    let ε : DZv Z w := E.e.symm !![(nq γ)⁻¹, 0; 0, 1]
    have hε : DI ε := (E.int _).2 (by
      rw [AlgEquiv.apply_symm_apply]; exact mi_mk hγu.inv.i0 i0_zero i0_zero i0_one)
    refine ⟨kD γ * dl w z * ε, ?_, fun k hk _ => ldp_cmp_gam h2 (u0_nat gδ) (u0_nat g1)
      (i0_sig d hw _) (X.int w hw) hi (hn ▸ Nat.cast_ne_zero.2 X.N_ne) hγ hε hk s1 s2⟩
    rw [nd_mul, nd_mul, nd_kD, hn, E.nd_symm, Matrix.det_fin_two_of]
    field_simp [hγu.ne]; ring
  · exact ⟨_, hn, fun k hk hk1 => ldp_cmp_unit (i0_sig d hw _) (X.sig_ne_loc w) (X.int w hw) hi
      (hn ▸ X.u0_N hw hM) hk hk1⟩

/-- The global matrix. -/
def mat' (z z' : DZ Z) : M3 Z.K :=
  comp (NN Z X.M : ℚ)⁻¹ ((NN Z X.M : ℚ)⁻¹ / Z.b₁) (sig d X.J) X.ζ z z'

theorem map_mat' {z z' : DZ Z} (hz : nd z = NN Z X.M) (w : Place) :
    (X.mat' z z').map (kl w) = cmp (algebraMap ℚ (Kv w) (sig d X.J)) (kl w X.ζ) (dl w z)
      (dl w z') := by
  rw [mat', map_comp, cmp, nd_dl hz, map_div₀, map_inv₀, map_natCast, map_natCast]

theorem exists_second {l : ℕ} {z : DZ Z} (hz : X.InCls l z) :
    ∃ z' : DZ Z, nd z' = NN Z X.M ∧ ∀ w, w ≠ Z.p → LDp 0 ((X.mat' z z').map (kl w)) := by
  classical
  have : ∀ w : Place, ∃ t : DZv Z w, w ≠ Z.p → nd t = NN Z X.M ∧ ∀ k, DI k → nd k = 1 →
      LDp 0 (cmp (algebraMap ℚ (Kv w) (sig d X.J)) (kl w X.ζ) (dl w z) (t * k)) := fun w => by
    by_cases hw : w = Z.p
    · exact ⟨1, fun h => absurd hw h⟩
    · obtain ⟨t, ht⟩ := X.exists_tgt' hz.norm hw (hz.int w hw)
      exact ⟨t, fun _ => ht⟩
  choose t ht using this
  obtain ⟨z', hz', h⟩ := exists_glue' X.N_ne hz.norm (finite_dvd X.M_ne).toFinset t
    fun w hw => (ht w hw).1
  refine ⟨z', hz', fun w hw => ?_⟩
  obtain ⟨k, hk, hk1, e⟩ := h w hw
  rw [X.map_mat' hz.norm, e]
  split_ifs with hT
  · exact (ht w hw).2 k hk hk1
  · have hM : ¬ w.prime ∣ X.M := fun h' => hT ((Set.Finite.mem_toFinset _).2 h')
    exact ldp_cmp_unit (i0_sig d hw _) (X.sig_ne_loc w) (X.int w hw) (hz.int w hw)
      (nd_dl hz.norm ▸ X.u0_N hw hM) hk hk1

end Mem

end

end OrbitLib
