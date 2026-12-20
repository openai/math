module

public import OAI.NumberTheory.ShaAV.AG.CI.Basic
public import OAI.NumberTheory.ShaAV.NN.Basic
public import Mathlib.Data.Set.Card

/-!
# Complete intersection input

Uniform regularity and exact intersection number.
-/

@[expose] public section

namespace SAV.CI

/-- High-degree interpolation, including the kernel statement. -/
structure Interp (X : PV) (d : ℕ) {ι : Type*} (f : ι → X → ℂ) (m : ℕ) : Prop where
  finite : (zeros f).Finite
  surj (a : zeros f → ℂ) : ∃ g ∈ X.forms m, ∀ x : zeros f, g x = a x
  kernel {g} : g ∈ X.forms m → (∀ x ∈ zeros f, g x = 0) →
    g ∈ Submodule.span ℂ {p | ∃ i, ∃ q ∈ X.forms (m-d), p = q * f i}

/-- Uniform interpolation bound. -/
def Bound (X : PV) (r : ℕ) : Prop :=
  ∀ {d : ℕ} {ι : Type} {f : ι → X → ℂ} {m : ℕ},
    0 < d → (∀ i, f i ∈ X.forms d) → X.Transverse d f → r * d ≤ m →
    Interp X d f m

class Theory [NNData] : Prop where
  bound (X : PV) : ∃ r ≥ 2, Bound X r
  card (X : AV) {d : ℕ} {f : Fin X.g → X → ℂ} :
    0 < d → (∀ i, f i ∈ X.forms d) → X.Transverse d f →
    (zeros f).ncard = X.e * d ^ X.g

end SAV.CI
