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

public import HomologyGrowth.CheapRebuilding.Eval
public import HomologyGrowth.CheapRebuilding.Torsion

@[expose] public section

/-!
# Detecting homology through a domination
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.openClassical false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace CheapRebuilding

noncomputable section
open Classical Finsupp
variable {B C D E : Type}

/-! ### Extension of scalars -/

section ext
variable (R : Type) [CommRing R]

/-- Chains with coefficients in `R`. -/
abbrev RC (B : Type) := B →₀ R
abbrev RM (B C : Type) := RC R B →ₗ[R] RC R C

/-- Cast an integer chain. -/
def cst : Ch B →ₗ[ℤ] RC R B := lin fun b => single b 1

/-- Extend an integer map to coefficients in `R`. -/
def extR (f : Mp B C) : RM R B C := Finsupp.linearCombination R fun b => cst R (f (bs b))

variable {R}

@[simp] theorem cst_single (b : B) (a : ℤ) : cst R (single b a) = single b (a : R) := by
  simp [cst]

@[simp] theorem extR_single (f : Mp B C) (b : B) (a : R) :
    extR R f (single b a) = a • cst R (f (bs b)) := by simp [extR]

@[simp] theorem extR_cst (f : Mp B C) (c : Ch B) : extR R f (cst R c) = cst R (f c) := by
  induction c using ch_ind with
  | h0 => simp
  | hadd c d hc hd => simp [hc, hd]
  | hs b a => rw [map_smul (cst R), map_smul f, map_smul (cst R), ← Int.cast_smul_eq_zsmul R,
    map_smul, ← Int.cast_smul_eq_zsmul R]; simp

theorem rm_ext {M : Type} [AddCommGroup M] [Module R M] {f g : RC R B →ₗ[R] M}
    (h : ∀ b, f (single b 1) = g (single b 1)) : f = g :=
  Finsupp.lhom_ext' fun b => LinearMap.ext_ring (h b)

theorem extR_comp (g : Mp C D) (f : Mp B C) (c : RC R B) :
    extR R (g ∘ₗ f) c = extR R g (extR R f c) := by
  have : extR R (g ∘ₗ f) = extR R g ∘ₗ extR R f := rm_ext fun b => by simp
  rw [this]; rfl

theorem extR_add (g f : Mp B C) (c : RC R B) :
    extR R (g + f) c = extR R g c + extR R f c := by
  have : extR R (g + f) = extR R g + extR R f := rm_ext fun b => by simp
  rw [this]; rfl

theorem extR_sub (g f : Mp B C) (c : RC R B) :
    extR R (g - f) c = extR R g c - extR R f c := by
  have : extR R (g - f) = extR R g - extR R f := rm_ext fun b => by simp
  rw [this]; rfl

theorem extR_id (c : RC R B) : extR R (LinearMap.id : Mp B B) c = c := by
  have : extR R (LinearMap.id : Mp B B) = LinearMap.id := rm_ext fun b => by simp
  rw [this]; rfl

theorem extR_zero (c : RC R B) : extR R (0 : Mp B C) c = 0 := by
  have : extR R (0 : Mp B C) = 0 := rm_ext fun b => by simp
  rw [this]; rfl

theorem rc_sum {M : Type} [AddCommGroup M] [Module R M] (f : RC R B →ₗ[R] M) (c : RC R B) :
    f c = ∑ b ∈ c.support, c b • f (single b 1) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_smul]; simp

/-- Support of a chain with coefficients in `R`. -/
def RS (p : B → Prop) (c : RC R B) : Prop := ∀ b, c b ≠ 0 → p b

theorem RS.zero {p : B → Prop} : RS p (0 : RC R B) := by simp [RS]

theorem RS.add {p : B → Prop} {c d : RC R B} (h : RS p c) (h' : RS p d) : RS p (c + d) :=
  fun b hb => by
    by_cases hc : c b = 0
    · exact h' b (by simpa [hc] using hb)
    · exact h b hc

theorem RS.smul {p : B → Prop} {c : RC R B} (h : RS p c) (a : R) : RS p (a • c) :=
  fun b hb => h b fun e => hb (by simp [e])

theorem RS.sgl {p : B → Prop} {b : B} (h : p b) (a : R) : RS p (Finsupp.single b a) :=
  fun b' hb' => by
    rw [Finsupp.single_apply] at hb'; split_ifs at hb' with e
    · exact e ▸ h
    · exact absurd rfl hb'

theorem RS.sum {p : B → Prop} {ι : Type} (t : Finset ι) (f : ι → RC R B)
    (h : ∀ i ∈ t, RS p (f i)) : RS p (∑ i ∈ t, f i) :=
  Finset.sum_induction f (RS p) (fun _ _ => RS.add) RS.zero h

theorem RS.mono {p q : B → Prop} {c : RC R B} (h : RS p c) (hpq : ∀ b, p b → q b) : RS q c :=
  fun b hb => hpq b (h b hb)

theorem Supp.cst {p : B → Prop} {c : Ch B} (h : Supp p c) : RS p (cst R c) := by
  rw [map_eq_sum]
  exact RS.sum _ _ fun b hb => by
    rw [cst_single, ← Int.cast_smul_eq_zsmul R]; exact (RS.sgl (h.mem hb) _).smul _

theorem RS.map {p : B → Prop} {q : C → Prop} {c : RC R B} (h : RS p c) (f : RM R B C)
    (hf : ∀ b, p b → RS q (f (single b 1))) : RS q (f c) := by
  rw [rc_sum]; exact RS.sum _ _ fun b hb => (hf b (h b (Finsupp.mem_support_iff.1 hb))).smul _

theorem RS.congr {p : B → Prop} {c : RC R B} {M : Type} [AddCommGroup M] [Module R M]
    (h : RS p c) (f g : RC R B →ₗ[R] M) (hfg : ∀ b, p b → f (single b 1) = g (single b 1)) :
    f c = g c := by
  rw [rc_sum f, rc_sum g]
  exact Finset.sum_congr rfl fun b hb => by rw [hfg b (h b (Finsupp.mem_support_iff.1 hb))]

/-- Transfer an identity between integer maps. -/
theorem RS.transfer {p : B → Prop} {c : RC R B} (h : RS p c) (f g : Mp B C)
    (hfg : ∀ b, p b → f (bs b) = g (bs b)) : extR R f c = extR R g c :=
  h.congr _ _ fun b hb => by simp [hfg b hb]

theorem Sh.rs {deg : B → ℕ} {deg' : C → ℕ} {s t r r' : ℕ} {f : Mp B C} (hf : Sh deg deg' s t f)
    {c : RC R B} (hc : RS (fun b => deg b = r) c) (e : r' + t = r + s := by omega) :
    RS (fun c => deg' c = r') (extR R f c) :=
  hc.map _ fun b hb => by
    rw [extR_single, one_smul]; exact Supp.cst (hf.hm ((hm_bs deg b).cast hb) e)

theorem rs_cp (deg : B → ℕ) (r : ℕ) (c : RC R B) :
    RS (fun b => deg b = r) (extR R (cp deg r) c) :=
  RS.map (p := fun _ => True) (fun _ _ => trivial) _ fun b _ => by
    rw [extR_single, one_smul]; exact Supp.cst (hm_cp deg r _)

theorem rs_cp_eq {deg : B → ℕ} {r : ℕ} {c : RC R B} (hc : RS (fun b => deg b = r) c) :
    extR R (cp deg r) c = c := by
  rw [hc.transfer (cp deg r) LinearMap.id fun b hb => ((hm_bs deg b).cast hb).cp_eq, extR_id]

theorem IsCx.rcp {deg : B → ℕ} {d : Mp B B} (h : IsCx deg d) (r : ℕ) (c : RC R B) :
    extR R (CheapRebuilding.cp deg r) (extR R d c) = extR R d (extR R (CheapRebuilding.cp deg (r + 1)) c) := by
  rw [← extR_comp, ← extR_comp, show CheapRebuilding.cp deg r ∘ₗ d = d ∘ₗ CheapRebuilding.cp deg (r + 1) from
    LinearMap.ext (h.cp r)]

theorem IsCx.rsq {deg : B → ℕ} {d : Mp B B} (h : IsCx deg d) (c : RC R B) :
    extR R d (extR R d c) = 0 := by
  rw [← extR_comp, show d ∘ₗ d = 0 from LinearMap.ext h.sq, extR_zero]

end ext

/-! ### Detecting boundaries -/

section det
variable (R : Type) [CommRing R]

/-- `z` is a boundary of degree `r`. -/
def IsBd (deg : B → ℕ) (d : Mp B B) (r : ℕ) (z : RC R B) : Prop :=
  ∃ c, RS (fun b => deg b = r + 1) c ∧ extR R d c = z

/-- `φ` detects exactly the boundaries among the cycles of degree `r`. -/
structure Det (deg : B → ℕ) (d : Mp B B) (r : ℕ) {Q : Type} [AddCommGroup Q] [Module R Q]
    (φ : RC R B →ₗ[R] Q) : Prop where
  bd : ∀ c, RS (fun b => deg b = r + 1) c → φ (extR R d c) = 0
  det : ∀ z, RS (fun b => deg b = r) z → extR R d z = 0 → φ z = 0 → IsBd R deg d r z

variable {R}

theorem isBd_of {deg : B → ℕ} {d : Mp B B} (hd : IsCx deg d) {r : ℕ} {z : RC R B}
    (hz : RS (fun b => deg b = r) z) (c : RC R B) (hc : extR R d c = z) : IsBd R deg d r z :=
  ⟨_, rs_cp deg (r + 1) c, by rw [← hd.rcp, hc, rs_cp_eq hz]⟩

/-- A homotopy retraction in degree `r`. -/
structure HRet (deg : B → ℕ) (d : Mp B B) (deg' : C → ℕ) (d' : Mp C C) (r : ℕ)
    (f : Mp B C) (g : Mp C B) (h : Mp B B) : Prop where
  cx : IsCx deg d
  sf : Sh deg deg' 0 0 f
  cf : ∀ c, Hm deg r c → d' (f c) = f (d c)
  cf' : ∀ c, Hm deg (r + 1) c → d' (f c) = f (d c)
  cg : ∀ c, Hm deg' (r + 1) c → d (g c) = g (d' c)
  hh : ∀ c, Hm deg r c → d (h c) + h (d c) = c - g (f c)

theorem Det.pull {deg : B → ℕ} {d : Mp B B} {deg' : C → ℕ} {d' : Mp C C} {r : ℕ}
    {f : Mp B C} {g : Mp C B} {h : Mp B B} (H : HRet deg d deg' d' r f g h)
    {Q : Type} [AddCommGroup Q] [Module R Q] {φ : RC R C →ₗ[R] Q} (hφ : Det R deg' d' r φ) :
    Det R deg d r (φ ∘ₗ extR R f) where
  bd c hc := by
    have := hc.transfer (f ∘ₗ d) (d' ∘ₗ f) fun b hb => (H.cf' _ ((hm_bs deg b).cast hb)).symm
    rw [extR_comp, extR_comp] at this
    rw [LinearMap.comp_apply, this]; exact hφ.bd _ (H.sf.rs hc)
  det z hz hdz hφz := by
    have e1 := hz.transfer (d' ∘ₗ f) (f ∘ₗ d) fun b hb => H.cf _ ((hm_bs deg b).cast hb)
    rw [extR_comp, extR_comp, hdz, map_zero] at e1
    obtain ⟨c, hc, e⟩ := hφ.det _ (H.sf.rs hz) e1 hφz
    have e2 := hc.transfer (d ∘ₗ g) (g ∘ₗ d') fun b hb => H.cg _ ((hm_bs deg' b).cast hb)
    rw [extR_comp, extR_comp, e] at e2
    have e3 := hz.transfer (d ∘ₗ h + h ∘ₗ d) (LinearMap.id - g ∘ₗ f) fun b hb =>
      H.hh _ ((hm_bs deg b).cast hb)
    simp only [extR_comp, extR_add, extR_sub, extR_id, hdz, map_zero, add_zero] at e3
    exact isBd_of H.cx hz (extR R h z + extR R g c) (by rw [map_add, e3, e2]; abel)

/-! ### Domination -/

/-- Relations presenting the homology of degree `r` inside `ℤ^E`. -/
def DomD.rel {deg : B → ℕ} {d : Mp B B} {k : ℕ} (D : DomD deg d k E) (r : ℕ) :
    E ⊕ {b // deg b = r + 1} → Ch E :=
  Sum.elim (fun e => D.dE (bs e)) fun b => D.u (d (bs b.1))

theorem DomD.nrm_rel {deg : B → ℕ} {d : Mp B B} {k M N : ℕ} (D : DomD deg d k E)
    (hd : IsCx deg d) {r : ℕ} (hr : r < k) (h1 : Bd M D.dE) (h2 : BdL deg k M D.u) (h3 : Bd N d)
    (i : E ⊕ {b // deg b = r + 1}) : nrm (D.rel r i) ≤ M + M * N := by
  rcases i with e | ⟨b, hb⟩
  · exact (h1 e).trans (by omega)
  · exact (h2.le' ((hd.hm ((hm_bs deg b).cast hb)).low hr) (h3 b)).trans (by omega)

variable (R) in
def relSpan {ι : Type} (v : ι → Ch E) : Submodule R (RC R E) :=
  Submodule.span R (Set.range fun i => cst R (v i))

theorem mem_relSpan {ι : Type} (v : ι → Ch E) (i : ι) : cst R (v i) ∈ relSpan R v :=
  Submodule.subset_span ⟨i, rfl⟩

theorem DomD.det {deg : B → ℕ} {d : Mp B B} {k : ℕ} (D : DomD deg d k E)
    (hd : IsCx deg d) {r : ℕ} (hr : r < k) :
    Det R deg d r ((relSpan R (D.rel r)).mkQ ∘ₗ extR R D.u) := by
  have hh : ∀ z : RC R B, RS (fun b => deg b = r) z → extR R d z = 0 →
      extR R d (extR R D.h z) = z - extR R D.v (extR R D.u z) := fun z hz hdz => by
    have e3 := hz.transfer (d ∘ₗ D.h + D.h ∘ₗ d) (LinearMap.id - D.v ∘ₗ D.u) fun b hb =>
      D.hh _ (low_bs (hb ▸ hr))
    simpa only [extR_comp, extR_add, extR_sub, extR_id, hdz, map_zero, add_zero] using e3
  have hbd : ∀ c : RC R B, RS (fun b => deg b = r + 1) c →
      extR R D.u (extR R d c) ∈ relSpan R (D.rel r) := fun c hc => by
    rw [← extR_comp, rc_sum]
    refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
    rw [extR_single, one_smul]
    exact mem_relSpan (D.rel r) (.inr ⟨b, hc b (Finsupp.mem_support_iff.1 hb)⟩)
  refine ⟨fun c hc => (Submodule.Quotient.mk_eq_zero _).2 (hbd c hc), fun z hz hdz hφ => ?_⟩
  have hle : relSpan R (D.rel r) ≤ (LinearMap.range (extR R d)).comap (extR R D.v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i | ⟨b, hb⟩, rfl⟩
    · refine ⟨extR R D.v (single i 1), ?_⟩
      simp only [DomD.rel, Sum.elim_inl, extR_cst, extR_single, one_smul, D.hv]
    · have hm : RS (fun b => deg b = r + 1) (single b (1 : R)) := RS.sgl (p := fun b => deg b = r + 1) hb 1
      have := hh _ (hd.sh.rs hm) (hd.rsq _)
      refine ⟨single b 1 - extR R D.h (extR R d (single b 1)), ?_⟩
      rw [map_sub, this, sub_sub_cancel]
      simp [DomD.rel]
  obtain ⟨c, hc⟩ := hle ((Submodule.Quotient.mk_eq_zero _).1 hφ)
  exact isBd_of hd hz (extR R D.h z + c) (by rw [map_add, hh z hz hdz, hc]; abel)

end det

end
end CheapRebuilding
