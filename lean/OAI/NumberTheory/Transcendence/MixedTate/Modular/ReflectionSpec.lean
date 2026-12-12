module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionGeometry
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Angular
public import OAI.NumberTheory.Transcendence.MixedTate.DA.POne

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Cell DAgm Analytic Form Kernel

/-- Construction of the Eisenstein symbols.

`W` is an arrangement complement, with finite action by symmetries (`act`).
`weight` extracts sign component. Precomposing unit symbols with `r` gives
a DA-symbol on all of Kuga. On `W` the resulting bottom forms will then be
computable as explicit symmetrized wedge products of angular forms.
The implication `detect` identifies such forms globally with the expected
Eisenstein differential. -/
structure SymbolChart {M : ℕ} [NeZero M] (S : CycleModel M) (m : ℕ)
    (G : Type) [Fintype G] where
  W : SmFT ℚ
  qp : IsQuasiProjective W.π
  j : W ⟶ S.K m
  unit : CycleIndex M m → Fin (m+1) → (W ⟶ SmFT.torus ℚ)
  r : (Q ℚ).obj (single (S.K m)) ⟶ (Q ℚ).obj (single W)
  act : G → (W ⟶ W)
  weight : G → ℚ
  j_r : (Q ℚ).map (singleMap j) ≫ r =
    ∑ g : G, weight g • (Q ℚ).map (singleMap (act g))
  detect (R : Rows M) (α : QForm (S.kuga m)) :
    QPull j.base α = ∑ g : G, (weight g : ℂ) •
      QPull (act g).base (∑ i : CycleIndex M m, (S.data.coef R.r i - S.data.coef R.s i) •
        tupleProd (fun k => QPull (unit i k).base angular)) →
      α = (tatePeriod ^ (m+2))⁻¹ • eisen S.toModel m R

class Reflection : Prop where
  /-- Splitting for the last negation. -/
  kummer {M : ℕ} {S : Model M} (c : KummerChart S) (m : ℕ) :
    ∃ r, r ≫ (Q ℚ).map (singleMap (c.π m)) = 𝟙 _ ∧
      (Q ℚ).map (singleMap (c.π m)) ≫ r =
        (2:ℚ)⁻¹ • (𝟙 _ + (Q ℚ).map (singleMap (S.lastNeg m)))
  /-- Eisenstein symbols. -/
  symbol {M : ℕ} [NeZero M] (S : CycleModel M) (m : ℕ) :
    ∃ (G : Type) (_ : Fintype G), Nonempty (SymbolChart S m G)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
