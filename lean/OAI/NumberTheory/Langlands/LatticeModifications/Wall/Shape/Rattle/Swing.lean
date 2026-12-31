module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Responds
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Second
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet

/-!
# Crossing viewed low to high

High ordnance A on S, low B on r.dst.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Shape.Rattle

open AG Ordnance

variable {R : Roster} {S : Shape R}

abbrev Hot.swingCorr [BM (Space R.k)] [Biv (Space R.k)] [Crossing R.p R.k R.n R.E]
    {r : S.Rattle} (z : r.Hot) :
    Corr R.p R.k (r.dst.profile z.i).word (S.profile z.i).word :=
  Corr.cast ((r.tip z.i).tgt z.h).symm ((r.tip z.i).src z.h).symm
    (Corr.cross R.p R.k z.a.pre z.a.y z.a.x z.a.post)

abbrev swingChord (r : S.Rattle) (A : Ordnance S) (B : Ordnance r.dst)
    {τ ρ : Type} (f : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)) :
    Chord (B.usingLabels A.D) τ A ρ :=
  ⟨r.Responds id,f,False⟩

end Shape.Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
