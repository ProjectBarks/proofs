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

public import QuaternionKernel.Orbital.Member
public import QuaternionKernel.Hyperbolic.Arch

/-!
# Flats of tori in the product of hyperbolic spaces
-/

@[expose] public section

open NumberField QuaternionKernel.Hyperbolic

namespace QuaternionKernel.Orbital

noncomputable section

/-- The eigenvalue `v` is determined by the traces of `v`, `u` and `v u`. -/
theorem eq_of_traces {𝕜 : Type} [Field 𝕜] {u v w : 𝕜} (hu : u ≠ 0) (h2 : u ^ 2 ≠ 1)
    (h1 : v + v⁻¹ = w + w⁻¹) (h3 : v * u + (v * u)⁻¹ = w * u + (w * u)⁻¹) : v = w := by
  have hδ := ne_inv_of_sq_ne_one hu h2
  rw [mul_inv, mul_inv] at h3
  have : (u - u⁻¹) * (v - w) = 0 := by linear_combination h3 - u⁻¹ * h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hδ)

theorem Quad.map_tr {k L 𝕜 : Type} [Field k] [NumberField k] [Field L] [NumberField L]
    [_root_.Algebra k L] [Field 𝕜] (Q : Quad k L) (φ : L →+* 𝕜) {x : L} (hx : x * Q.σ x = 1) :
    φ (algebraMap k L (Q.tr x)) = φ x + (φ x)⁻¹ := by
  rw [Q.algebraMap_tr, map_add, Q.σ_eq_inv hx, map_inv₀]

theorem Quad.norm_mul {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
    [_root_.Algebra k L] (Q : Quad k L) {x y : L} (hx : x * Q.σ x = 1) (hy : y * Q.σ y = 1) :
    x * y * Q.σ (x * y) = 1 := by
  rw [map_mul, mul_mul_mul_comm, hx, hy, mul_one]

theorem Quad.norm_of_mem {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
    [_root_.Algebra k L] (Q : Quad k L) {u : (𝓞 L)ˣ} (hu : u ∈ Q.U1) : (u : L) * Q.σ u = 1 :=
  Q.norm_of_nm (Q.mem_U1_iff_norm.1 hu)

/-- A frame for the torus `ψ L` in which `ψ x` has eigenvalue `φ x`. -/
theorem exists_torus_frame {k L 𝕜 : Type} [Field k] [NumberField k] [Field L] [NumberField L]
    [_root_.Algebra k L] [Field 𝕜] {a b : k} (Q : Quad k L) (ψ : L →ₐ[k] Quat a b)
    (rep : SL1 a b →* SL2 𝕜) (φ : L →+* 𝕜)
    (htr : ∀ g, tr2 (rep g) = φ (algebraMap k L g.tr)) {t : L} (ht : t * Q.σ t = 1)
    (hσ : Q.σ t ≠ t) :
    ∃ h : SL2 𝕜, ∀ (x : L) (hx : x * Q.σ x = 1),
      InTorus h (rep (Q.toG ψ x hx)) ∧ eig h (rep (Q.toG ψ x hx)) = φ x := by
  have hne : ∀ {x : L}, x * Q.σ x = 1 → φ x ≠ 0 := fun hx => (map_ne_zero φ).2 (ne_zero_of_norm hx)
  have hT : ∀ (x : L) (hx : x * Q.σ x = 1), tr2 (rep (Q.toG ψ x hx)) = φ x + (φ x)⁻¹ :=
    fun x hx => by rw [htr, Q.tr_toG, Q.map_tr φ hx]
  have h2 : φ t ^ 2 ≠ 1 := fun e => hσ (by
    rw [Q.σ_eq_inv ht]
    exact (eq_inv_of_mul_eq_one_right (φ.injective (by rwa [map_mul, map_one, ← sq]))).symm)
  obtain ⟨h, -, he, hc⟩ := exists_frame (hne ht) h2 (hT t ht)
  refine ⟨h, fun x hx => ?_⟩
  have hmul : ∀ (x y : L) (hx : x * Q.σ x = 1) (hy : y * Q.σ y = 1),
      rep (Q.toG ψ x hx) * rep (Q.toG ψ y hy) = rep (Q.toG ψ (x * y) (Q.norm_mul hx hy)) :=
    fun x y _ _ => by rw [← map_mul]; congr 1; exact SL1.ext (map_mul ψ x y).symm
  have hcomm : ∀ (x : L) (hx : x * Q.σ x = 1), InTorus h (rep (Q.toG ψ x hx)) := fun x hx =>
    hc _ (by rw [hmul, hmul]; congr 1; exact SL1.ext (congrArg ψ (mul_comm x t)))
  refine ⟨hcomm x hx, eq_of_traces (hne ht) h2 ?_ ?_⟩
  · rw [← (hcomm x hx).tr2_eq, hT]
  · have := (hcomm _ (Q.norm_mul hx ht)).tr2_eq
    rw [hT, ← hmul x t hx ht, (hcomm x hx).eig_mul (hcomm t ht), he, map_mul] at this
    exact this.symm

/-- Lifting a complex embedding to an archimedean field. -/
theorem exists_lift_archF (b : Bool) {L : Type} [Field L] (φ : L →+* ℂ)
    (h : b = true → ∀ x, (φ x).im = 0) : ∃ φ' : L →+* ArchF b, ∀ x, ArchF.toC b (φ' x) = φ x := by
  cases b
  · exact ⟨φ, fun _ => rfl⟩
  · have hr : ComplexEmbedding.IsReal φ := by
      rw [ComplexEmbedding.isReal_iff]
      exact RingHom.ext fun x => Complex.conj_eq_iff_im.2 (h rfl x)
    exact ⟨hr.embedding, hr.coe_embedding_apply⟩

variable {D : Alg} {L : Type} [Field L] [NumberField L] [_root_.Algebra D.k L] {Q : Quad D.k L}

/-- An embedding of `L` into the field of the factor `w`. -/
theorem exists_archEmb (S : Split Q D.Inf) (w : D.Inf) (hw : under D.k (S.pl w) = w.1) :
    ∃ φ : L →+* ArchF (archB D w), (∀ a, φ (algebraMap D.k L a) = archEmb D w a) ∧
      ∀ x, ‖φ x‖ = S.pl w x := by
  obtain ⟨φ, hφ, he⟩ := exists_ext (k := D.k) (S.pl w)
  rw [hw] at he
  obtain ⟨φ', hφ'⟩ := exists_lift_archF (archB D w) φ fun hb x => by
    have hreal := (archB_eq_true D).1 hb
    have : (S.pl w).IsReal := by
      by_contra h
      exact (S.moved w) ((Q.conj_eq_iff _).2 (InfinitePlace.isRamified_iff.2
        ⟨InfinitePlace.not_isReal_iff_isComplex.1 h, by
          change (under D.k (S.pl w)).IsReal; rwa [hw]⟩))
    rw [← hφ] at this
    exact Complex.conj_eq_iff_im.1
      (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 this)) x)
  exact ⟨φ', fun a => (ArchF.toC _).injective (by rw [hφ', he, toC_archEmb]),
    fun x => by rw [← ArchF.norm_toC, hφ', ← hφ, InfinitePlace.apply]⟩

/-- The component at `w` of the embedding into `G_inf`. -/
def repAt (w : D.Inf) : D.G →* SL2 (ArchF (archB D w)) :=
  (Pi.evalMonoidHom _ w).comp (toGArch D)

/-- A frame in which the torus `ψ L` translates by `lg`. -/
theorem exists_torusFlat (S : Split Q D.Inf) (hw : ∀ w, under D.k (S.pl w) = w.1)
    (ψ : L →ₐ[D.k] D.D) {t : L} (ht : t * Q.σ t = 1) (hσ : Q.σ t ≠ t) :
    ∃ h : GArch D, ∀ (x : L) (hx : x * Q.σ x = 1),
      HInf.InFlatTorus h (toGArch D (Q.toG ψ x hx)) ∧
        HInf.lg h (toGArch D (Q.toG ψ x hx)) = S.lg x := by
  choose φ hφ hn using fun w => exists_archEmb S w (hw w)
  choose h H using fun w => exists_torus_frame Q ψ (repAt w) (φ w)
    (fun g => by rw [hφ]; exact tr2_toGArch D g w) ht hσ
  refine ⟨h, fun x hx => ⟨fun w => (H w x hx).1, funext fun w => ?_⟩⟩
  change tlen (eig (h w) (repAt w _)) = _
  rw [(H w x hx).2, tlen, hn]; rfl

end

end QuaternionKernel.Orbital
