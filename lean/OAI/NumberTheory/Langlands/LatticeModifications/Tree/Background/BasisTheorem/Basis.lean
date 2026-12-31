module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Defs

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open _root_.CategoryTheory Supply Emission

/-- Background of §87.1 for the unary stations in our design.

* Actual D⁺ of the station and actual prices.
* Seeds at least all generating vertices (up to iso), at their
  widths in the graph. Seed width is the declared rational label,
  in the singleton direction.
* Arbitrary coefficients and actual evaluators. Takes boxes as input:
  see `SlotTheorem` for these for the `Canonical` tester model.
* Some of the one-edge hypotheses of `trees:quotient` are here:
  wire readings; degree zero on seeds at positive totals.

Conclusion: all of the background needed, in the vocabulary
of the trees theorem.
-/
def BasisTheorem : Prop :=
  ∀ [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
    {U : UFrame I} {F : Face} {m : T.Records} {p s d},
    x.Age U p s d F m →
    ∀ [Subsingleton F] (i : F),
    let V := x.venue U .direct F m
    let g := (x.scene U F m).gen .direct
    ∀ {S : Type} {w : S → ℝ}
      {W : Ac.{0}} [Abel W] [Measured W]
      {Coef : TriCat.{0}} {Q : Price Coef} {H : AF Coef.ac W}
      {Γ : S → V.C.triCat ⥤ Coef}
      {Seed : ℝ → V.C.Obj → Prop},
    let X : Node w W :=
      ⟨⟨V.C.triCat, fun z => V.P.price (fun _ => z), Coef, Q, Γ⟩, H⟩
    (∀ a, ∃ A, Nonempty (A ≅ g.obj a) ∧ Seed (a.1.val.width i.val) A) →
    (∃ b, X.Boxes (F.degrees s i) b) →
    Q.Zeroth H →
    (∀ {a A} t, Seed a A → 0 < a + w t → X.Pure t A) →
    X.Basis Seed (F.degrees s i)

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
