module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Ferry
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.FineUndo

/-!
# Ferrying with regular dye reads
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

variable (A)
    {P : Post (A.usingLabels B.D) σ Unit X} {Q : Post B τ Unit Y}
    {j : ℕ} {ξ : X.E} {η : Y.E} {f : Chord (A.usingLabels B.D) σ B τ}
    {s : ℤ} {g : R.JAll}

lemma Ships.regular
    (h : P.Ships Q j ξ η f (fun x y => y.Reads 1 s some x P.U))
    {b c} (v : P.Valid b) (w : Q.Valid c)
    (le : Q.U ≤ P.U) :
    P.Ferries Q j ξ η f id s :=
  h.ferries v w tendsto_id fun x δ => reads_flood δ s le x.plaque

lemma Ships.shifted
    (h : P.Ships Q j ξ η f (fun x y => y.Reads g s some x P.U))
    {b c} (v : P.Valid b) (w : Q.Valid c)
    (le : oldLevel g Q.U ≤ P.U) :
    P.Ferries Q j ξ η f (retreat g) s :=
  h.ferries v w (tendsto_retreat g) fun x δ => reads_undo δ g s le x.plaque

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
