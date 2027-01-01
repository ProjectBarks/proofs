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

public import QuaternionKernel.Iface.Family
public import QuaternionKernel.Boxes.Defs

/-!
# Shared vocabulary for Sections 4 and 5 and Lemma 18
-/

@[expose] public section

open NumberField IsDedekindDomain

namespace QuaternionKernel

noncomputable section

section Count

variable (k : Type) [Field k] [NumberField k]

/-- `y^(-1/d)` for `d = [k : ℚ]`. -/
def invRoot (y : ℝ) : ℝ := y ^ (-(1 / (Module.finrank ℚ k : ℝ)))

/-- **Lemma 8** in abstract form. -/
def BrunSieve : Prop :=
  ∃ κ : ℕ, 1 ≤ κ ∧
    ∀ {α : Type} (w : ℝ) (S : Finset α) (Y E : ℝ) (P : Finset (Place k))
      (bad : Place k → α → Prop) [∀ q x, Decidable (bad q x)] (g : Place k → ℝ),
      5 ≤ w → 0 ≤ Y → 0 ≤ E →
      (∀ q ∈ P, 5 ≤ (Ideal.absNorm q.asIdeal : ℝ) ∧ (Ideal.absNorm q.asIdeal : ℝ) < w) →
      (∀ q ∈ P, 0 ≤ g q ∧ g q ≤ 2 / (Ideal.absNorm q.asIdeal : ℝ)) →
      (∀ J ⊆ P, |((S.filter fun x => ∀ q ∈ J, bad q x).card : ℝ) - Y * ∏ q ∈ J, g q| ≤
        E * ∏ q ∈ J, (Ideal.absNorm q.asIdeal : ℝ)) →
      |((S.filter fun x => ∀ q ∈ P, ¬ bad q x).card : ℝ) - Y * ∏ q ∈ P, (1 - g q)| ≤
        Y * (∏ q ∈ P, (1 - g q)) / 2 + E * w ^ κ

open Classical in
/-- **Lemma 8** on a box: each prime `q ∈ P`, coprime to `I₀`, excludes at most two residue
classes modulo `q`. -/
def BoxSieve : Prop :=
  ∃ κ : ℕ, 1 ≤ κ ∧ ∀ (B : Boxes.Box k) (I₀ : Ideal (𝓞 k)) (z₀ : 𝓞 k) (w : ℝ)
      (P : Finset (Place k)) (T : Place k → Finset (𝓞 k)),
      I₀ ≠ ⊥ → 5 ≤ w → (∀ q ∈ P, 5 ≤ absNm q.asIdeal ∧ absNm q.asIdeal < w) →
      (∀ q ∈ P, IsCoprime q.asIdeal I₀ ∧ (T q).card ≤ 2 ∧
        ∀ r ∈ T q, ∀ s ∈ T q, r - s ∈ q.asIdeal → r = s) →
      |(((B.pts I₀ z₀).filter fun z => ∀ q ∈ P, ∀ r ∈ T q, z - r ∉ q.asIdeal).card : ℝ) -
          B.size I₀ * ∏ q ∈ P, (1 - ((T q).card : ℝ) / absNm q.asIdeal)| ≤
        B.size I₀ * (∏ q ∈ P, (1 - ((T q).card : ℝ) / absNm q.asIdeal)) / 2 +
          (B.size I₀ ^ (1 - 1 / (Module.finrank ℚ k : ℝ)) + 1) * w ^ κ

variable {k}

/-- `n ∈ Rg(w)`: every prime factor of `n` has norm at least `w`. -/
def RoughIdl (w : ℝ) (n : Ideal (𝓞 k)) : Prop :=
  n ≠ 0 ∧ ∀ q : Ideal (𝓞 k), Prime q → q ∣ n → w ≤ absNm q

/-- `∑_{n ∈ F} 1 / Nm(n)`. -/
def recSum (F : Finset (Ideal (𝓞 k))) : ℝ := ∑ n ∈ F, 1 / absNm n

variable (k)

/-- **Lemma 9(a)** in explicit form. -/
def SumRough (C : ℝ) : Prop :=
  ∀ w Y : ℕ, 5 ≤ w → w ≤ Y → ∀ F : Finset (Ideal (𝓞 k)),
    (∀ n ∈ F, RoughIdl w n ∧ Ideal.absNorm n ≤ Y) → recSum F ≤ C * Real.log Y / Real.log w

/-- **Lemma 9(b)** in explicit form. -/
def SumWindow (C : ℝ) (κ : ℕ) : Prop :=
  ∀ v w y Y : ℕ, 5 ≤ v → v ≤ w → w ≤ y → y ≤ Y → ∀ F : Finset (Ideal (𝓞 k)),
    (∀ n ∈ F, RoughIdl w n ∧ y ≤ Ideal.absNorm n ∧ Ideal.absNorm n < Y) →
    recSum F ≤ (Real.log ((Y : ℝ) / y) + 1) *
      (C / Real.log v + C * (v : ℝ) ^ κ * invRoot k y)

variable {k}

/-- **Lemma 9(c)** in explicit form. -/
def SumClass {excl : Finset (Place k)} (D : Detector excl) (C : ℝ) (κ : ℕ) (E : ℝ) : Prop :=
  ∀ v w Y : ℕ, 5 ≤ v → v ≤ w → w ≤ Y → ∀ (x : D.G) (F : Finset (Ideal (𝓞 k))),
    (∀ n ∈ F, RoughIdl w n ∧ PrimeTo excl n ∧ n ≠ 1 ∧ D.det n = x ∧ Ideal.absNorm n < Y) →
    recSum F ≤ (Real.log ((Y : ℝ) / w) + 1) *
      (C * (1 / (Fintype.card D.G : ℝ)) / Real.log v + E * (v : ℝ) ^ κ * invRoot k w)

variable (k)

/-- **Lemma 9.** The constants `C` and `κ` are chosen before the detector. -/
def IdealSums : Prop :=
  ∃ (C : ℝ) (κ : ℕ), 0 < C ∧ SumRough k C ∧ SumWindow k C κ ∧
    ∀ (excl : Finset (Place k)) (D : Detector excl), ∃ E : ℝ, 0 ≤ E ∧ SumClass D C κ E

/-- **Lemma 18.** For large `Qd`, every quadratic extension `L = k(√F)` with
`|disc L| ≤ Qd`, except those in the square class of one `e`, satisfies
`|Cl(L)| Reg_L ≥ c₅ |disc L|^{1/2} / log Qd`. -/
def ClassBound : Prop :=
  ∃ c₅ Q₀ : ℝ, 0 < c₅ ∧ ∀ Qd : ℝ, Q₀ ≤ Qd → ∃ e : k, e ≠ 0 ∧
    ∀ (L : Type) [Field L] [NumberField L] [Algebra k L] (F : k), Module.finrank k L = 2 →
      ¬ IsSquare F → (∃ α : L, α ^ 2 = algebraMap k L F) → ¬ IsSquare (F * e) →
      |(discr L : ℝ)| ≤ Qd →
      c₅ * √|(discr L : ℝ)| / Real.log Qd ≤ classNumber L * Units.regulator L

end Count

namespace Fixed

variable {Z : Setup} (B : Fixed Z)

/-- Admissible moduli for Proposition 10. -/
def GoodModulus (Qv : Finset (Place Z.k)) (M : Ideal (𝓞 Z.k)) : Prop :=
  M ≠ ⊥ ∧ (∀ v : Place Z.k, M ≤ v.asIdeal ↔ v ∈ B.T₀ ∨ v ∈ Qv) ∧ prodV B.q₀ ^ 2 ∣ M

/-- **Proposition 10** for admissible sets of size `m`. -/
def CleanCount (m : ℕ) : Prop :=
  ∃ (c₉ η : ℝ) (e : ℕ), 0 < c₉ ∧ 0 < η ∧
    ∀ Qv, B.AdmSet m Qv → ∀ M, B.GoodModulus Qv M → ∃ X₀ : ℝ,
      ∀ (A c z₀ : 𝓞 Z.k) (Bx : Boxes.Box Z.k), X₀ ≤ Bx.size M → FamParams Z A c →
        (∀ z ∈ Bx.pts M z₀, B.Shaped A c z ∧ FamSplits Qv A c z ∧
          1 < absNm (B.cls z) ∧ absNm (B.cls z) ≤ Bx.size M ^ (1 + η) ∧
          1 < absNm (B.cls (famH A c z)) ∧ absNm (B.cls (famH A c z)) ≤ Bx.size M ^ (1 + η)) →
        ∃ U ⊆ Bx.pts M z₀, c₉ * Bx.size M / Real.log (Bx.size M) ^ e ≤ U.card ∧
          ∀ z ∈ U, Squarefree (B.cls (radF A c z)) ∧ B.Clean Qv z (famH A c z)

end Fixed

end

end QuaternionKernel
