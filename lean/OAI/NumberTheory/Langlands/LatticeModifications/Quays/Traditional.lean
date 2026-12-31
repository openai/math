module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Fair
public import OAI.AlgebraicGeometry.Langlands.Berk.Low
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Acoustics

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open AlgebraicGeometry.Langlands

open AG Space Wall Berk MulOpposite Sampling

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Wall.Deck O Empty} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F}

/-- Sampler curvature hypotheses, with literal sweeps interpretation.

Use u (possibly after stopping the original), for the plaque label d.
`below` and `location` as `Sampling.Potential`.
For curvature, test on analytical arcs following prescribed marked
reductions at all spectral points:
* framed arc with constant selected marked reduction;
* sweeping arc following moving selected marked curve in reduction.
  Include presentation through plaque shifts. We also require explicit
  certification on classical points (so selected).
In the sweeping case use branch-length correction of total slope L-degree:
local lower comparison after subtracting such correction.
Cofinal clips allowed (cofinal below b for sweeps):
for any clip level m (sweeps: m < b), test after first
stopping u at some b' ≥ m (could simply use b' = ∞).
-/
structure Traditional (ct : Y.Activation r C) (s : Y.special.gd.Pixel)
    (Z : Set (Y.space F.ring)) (L : EPicR s.gd)
    (d : D.Stone) (b : EReal) (u : C.Strings → EReal) : Prop where
  below : ∃ m : ℝ, ∀ x, ↑m ≤ u x
  location (f : C.Framed) : u f.strings < b → ct.pt d f 0 ∈ Z
  flat {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (hA : IsCurve A)
      (p : RootPt Y.special R.home) (hp : point p.pt ⊥ ∈ s.set) (he : d ∈ p.event r)
      (v : C.Tune (F.perf A)) (hv : Stationary ct p v)
      (hc : ∀ z, ct.root d (v.map (F.eval z)).toFramed 0 = p) :
    ∀ x ∈ inner F.K A, ∀ m : ℝ, ∃ b' ≥ (m : EReal),
      Low x fun z => min b' (u (v.map (F.eval z)).toFramed.strings)
  sweep {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {K : CFF.FunctionField R.k} {T U : Finset K.Places}
      (g : BG Y.special K T)
      (hg : point g.gen.pt ⊥ ∈ s.set) (moving : Moving g)
      (i : R.JAll) (he : op i • d ∈ g.event r)
      (ρ : K.Places → ℝ) (hs : CFF.Strict F.K U ρ)
      (Γ : CFF.Frame F.K U A) (hf : Γ.Full ρ)
      (v : (A →ₐ[F.K] F.K) → C.Strings) (hv : Underway ct g Γ v)
      (hc : ∀ z, ∃ f : C.Framed, f.strings = v z ∧
        ct.root (op i • d) f 0 = g.center (Γ.branch z).w) :
    ∀ x ∈ Γ.inside ρ, ∀ m : ℝ, ↑m < b → ∃ q, (∑ w ∈ U, q w) = price L g ∧
      ∃ b' ≥ (m : EReal), Low x fun z => min b' (u (i • v z)) - Γ.slope q (Berk.pt z)

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
