module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Result
public import OAI.NumberTheory.Transcendence.MixedTate.TateField

/-!
# Theorem on jets of Shimura uniformization (Paper 2)

`Theorem` below is the statement, for one datum. The same statement
gives the joint version on products; see the binary product theorem.

Conventions:

* Work over k (algebraic numbers = qbar). A connected canonical model
  over k is understood in the usual way: smooth quasi-projective
  k-model of a connected Shimura variety with special points defined
  over k. This is determined up to unique isomorphism compatible
  with uniformization. Existence and uniqueness are theorems here.
  (Nothing about descent below k or a reciprocity law is needed.)
* Use a pointed datum (G,x), level Γ acting freely (after dividing out
  the kernel) on the chosen domain component. All neat levels are
  covered, including adelic uniformization with any finite adelic
  coordinate. Use an adapter A to Siegel coordinates. Adapters always
  exist under the hypothesis of the paper. See also:
  `MixedTate.Jets.{Datum,Model,Level,LevelDatum}`,
  in particular `Domains`, `Models` and `LevelDatumTheory`.
* For compact dual coordinates, take the Lagrangian realization
  specified by the adapter. On the domain the flag lies in one
  canonical chart; the flag coordinates are τ. For orbits use all k-GL
  charts. See `MixedTate.Jets.Result` for the conclusion vocabulary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Exponential.Siegel Groups Matrix
open scoped Matrix.Norms.Elementwise

/-- Jets of inverse uniformization.

For any arithmetic level with free effective action, for any lift τ of
any algebraic point, in any local étale coordinates y centered there,
for k or FT or any intermediate base E, we have the orbit and tower results.

d is the minimum special dimension; e the effective MT dimension on the
compact dual. -/
def Theorem : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (GL n ℂ)} {x : HMap n} {g : ℕ}
    (A : Adapter G x g)
    (Γ : Subgroup G), Arithmetic Γ → ActionFree G x Γ →
    ∀ (S : Var) (u : Dom A.D → pts S), Model A.D (A.level Γ) S u →
    ∀ τ, Arith (u τ) →
    ∀ {ι : Type} [Fintype ι]
      (y : pts S → ι → ℂ), LocalCoord (u τ) y →
      (∃ f, Branch τ (y ∘ u) f) ∧
      ∀ f, Branch τ (y ∘ u) f →
      ∀ E ≤ FT, Result E τ.val (A.minDim u (u τ)) (effective A.H τ.val) (invJet f)

end OAI.NumberTheory.Transcendence.MixedTate.Jets
