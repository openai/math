module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedGrade
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Unravel

/-!
# Reading the RHS of the center trace formula

The vacuum echo of the transpose applied to a generator can be read
as literal integration along the marker cycle (tensor of the restriction,
times the auxiliary monomial), followed by the weighted postmark sum.

* `x`: a bounded marked class.
* `c.Witness ζ x p`: includes the PD identity for restriction over
  the bare tile at postmark ζ; p a polynomial in its legs.
* `c.card`: integral on the special-fiber marker.
* `MarkCH.inject`: putting weights on the generator.
* `g.flare.made`: the correspondence used in `Fret`.

Thus the expression used in `Fret` has the literal meaning even though
presented there as a transpose. Degree i here counts **before**
multiplying in the auxiliary monomial.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  [MarkActionLaws R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E]

/-- Properties reading the right side. -/
structure Reader (c : S.Center) : Prop where
  polynomial {a} (ζ : Postmark R.p R.k R.n R.σ a)
      {x : S.Scroll c.i a} {i : ℕ} :
    x.HasDegree ((i : ℤ) - wordDim c.profile.word) →
    ∃ p, c.Witness ζ x p ∧ p.IsHomogeneous i
  negative {a} {x : S.Scroll c.i a} {i : ℤ} :
    x.HasDegree (i - wordDim c.profile.word) → i < 0 → x = 0
  coeff {a} (ζ : Postmark R.p R.k R.n R.σ a)
      {z : c.Quill} {s : c.Pavilion} {q : c.Ink}
      (g : c.Jamboree z s q) (x : S.Scroll c.i a) (p) (e) :
    c.Spec z q → c.Witness ζ x p → e ≤ c.profile.dim →
    ζ.weight (bounded.act (Corr.transpose (g.flare.made (c.profile.dim - e))) x) =
      c.card z (c.tensor p e)
  bareCoeff [S.NoAux] {a} (ζ : Postmark R.p R.k R.n R.σ a)
      (k : c.Chronicle) (x : S.Scroll c.i a) (p) (e) :
    c.Witness ζ x p →
    ζ.weight (bounded.act (Corr.transpose (k.flare.made e)) x) =
      spot (c.cut p)
  mean {a} [Fintype (Postmark R.p R.k R.n R.σ a)]
      {z : c.Quill} {s : c.Pavilion} {q : c.Ink}
      {D : Setting R} (ν : D.Trace) (hν : D.Balanced ν) (A)
      (g : c.Jamboree z s q) (x : S.Scroll c.i a) (u) (e)
      (j : Postmark R.p R.k R.n R.σ a → R.J) (p : Postmark R.p R.k R.n R.σ a → c.TintPoly) :
    D.Coin A → c.Spec z q → e ≤ c.profile.dim →
    (∀ ζ, Postmark.Seal ζ (j ζ)) → (∀ ζ, c.Witness ζ x (p ζ)) →
    ν.mean hν A (MarkCH.echo D.wtRep
      (MarkCH.act D.wtRep (Corr.transpose (g.flare.made (c.profile.dim - e)))
        (MarkCH.inject D.wtRep x u))) =
      ∑ ζ, (c.card z (c.tensor (p ζ) e) : ℂ) * ν.mean hν A (D.wtRep (j ζ)⁻¹ u)

variable
  [ChartChow R.k] [ChernAPI R.k]
  [ReelBase R] [ReelLegend R]
  [CourtAPI] [MassAPI R.k] [FlatAPI R.k]
  [CycleAPI R.k] [ChowPointAPI R.k]
  [Mosaic.MossVelvetLaw R.p R.k R.n R.E]
  [PostmarkAPI R.p R.k R.n R.E]
  [MarkGrade R.p R.k R.n R.E]
  [R.Valid]

lemma Radium.reader {c : S.Center} {l} (d : c.Radium l) : c.Reader where
  polynomial ζ _ _ h := (d.witness ζ h).imp fun _ v => ⟨v.1,v.2.1⟩
  negative hx hi := MarkGrade.vanish hx (.inr (by unfold profile; omega))
  coeff _ _ _ _ _ _ _ _ spec hp he := by
    rw [d.complement spec _ he,d.stitch hp]
    rfl
  bareCoeff ζ k x p e hp := by
    have h := d.stitch hp 1
    rw [mul_one, c.readTint_eq] at h
    exact h.symm
  mean ν hν A g x u e j p co spec he hj hp := by
    have inv r (hr : r ∈ J.unit ..) (y) :
        ν.mean hν A ((Setting.wtRep _) r y) = ν.mean hν A y :=
      ν.mean_invariant hν co.clopen _ (co.fixed _ (R.wtDiag_unit hr)) _
    refine (Amber.pluck_inject _ (Corr.transpose (g.flare.made _)) x u
      (ν.mean hν A).toLinearMap inv j hj).trans ?_
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [d.complement spec _ he, d.stitch (hp ζ)]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
