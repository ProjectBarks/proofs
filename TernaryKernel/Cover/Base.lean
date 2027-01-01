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

public import TernaryKernel.Quaternion.Metaplectic.Main
public import TernaryKernel.Quaternion.Inputs.UseR

/-!
# An abstract cover of the adelic group of a quaternion algebra

Only the adelic group `X.A` and the diagonal `X.θ ∘ X.ι` of `X` are used.
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option linter.all false

open Full Full.Group QInputs QMetaplectic

namespace HQm

/-- A central extension of `X.A` by `𝔽_q` with a global splitting and a splitting over
`K(lev)`. -/
structure HQ {Z : Setup} (X : Completion Z) (q : ℕ) where
  prime : q.Prime
  Ext : Type
  [grp : Group Ext]
  proj : Ext →* X.A
  emb : ZMod q → Ext
  emb_add : ∀ a b, emb (a + b) = emb a * emb b
  cen : ∀ a e, e * emb a = emb a * e
  emb_inj : Function.Injective emb
  proj_emb : ∀ a, proj (emb a) = 1
  ker : ∀ e, proj e = 1 → ∃ a, emb a = e
  surj : ∀ a, ∃ e, proj e = a
  σ : Subgroup Ext
  σ_inj : ∀ a, emb a ∈ σ → a = 0
  lev : Z.Lev
  cover_σ : ∀ {a : X.A}, a ∈ Kl X lev → ∃ e ∈ σ, proj e = a
  gl : Z.G →* Ext
  proj_gl : ∀ g, proj (gl g) = X.θ (X.ι g)
  /-- Further places to be treated as bad. -/
  extra : Finset (Place Z.k)

attribute [instance] HQ.grp

variable {Z : Setup} {X : Completion Z} {q : ℕ}

abbrev HQ.cover (P : HQ X q) {G : Type} [Group G] (j : G →* X.A) (hj : Function.Injective j) :
    Cover G X.A q where
  E := P.Ext
  θ := P.proj
  j := j
  j_inj := hj
  ι := P.emb
  ι_add := P.emb_add
  cen := P.cen
  ι_inj := P.emb_inj
  θ_ι := P.proj_emb
  ker := P.ker
  surj g := P.surj (j g)
  σ := P.σ
  σ_inj := P.σ_inj

end HQm
