module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Ordnance Filter Setting Lab

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {X Y : Node R.k}

/-- A straight-leg interface out of a chamber (or within a joint year).
Includes the sector shift. -/
structure Door (A : Ordnance S) (P : Post (A.usingLabels B.D) σ Unit X)
    (Q : Post B τ Unit Y)
    (f : Chord (A.usingLabels B.D) σ B τ) (s : ℤ) (p : Y.Roof X) :
    Prop where
  permits : P.Permits Q f (fun x y => y.Reads 1 s some x P.U) p
  le : Q.U ≤ P.U

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

/-- Coherence of pricing in this year. -/
structure Hall (Q : Post B τ Unit Y) (b : B.ChartBook τ) : Prop where
  valid : Q.Valid b
  enters : Door B Q Q (.refl ..) 0 (.refl _)
  equal {j : ℕ} {ξ η} (e : EO.part j ξ = EO.part j η) : Q.Tunes b j ξ η .equal
  scale {j : ℕ} {ξ η} (q : ℚ) (e : EO.part j ξ = q • EO.part j η) :
    Q.Tunes b j ξ η (.scale q)
  mixes {j : ℕ} {ξ η ζ} (q : ℚ) (e : EO.part j ξ = EO.part j η + q • EO.part j ζ) :
    Q.Mixes b j ξ η ζ q
  issues (j ξ) : Q.Issues j ξ (fun w => w.Valid b)

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
