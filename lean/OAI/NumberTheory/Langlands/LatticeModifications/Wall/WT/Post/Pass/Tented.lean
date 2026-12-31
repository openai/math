module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer.Carry.CarryBag
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Passage

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT.Post
open Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [CarryAPI R.toGround]
    {X Y : Node R.k}
    {P : Post (A.usingLabels B.D) σ Unit X} {Q : Post B τ Unit Y}
    {a : (A.usingLabels B.D).ChartBook σ} {b : B.ChartBook τ}
    {j : ℕ}

namespace Pass

variable {f : Chord (A.usingLabels B.D) σ B τ} {s : ℤ} {p : Y.Roof X}
    {i : P.cells} {k : Q.cells}
    {ξ : X.E} {η : Y.E}
    (l : Pass A P Q f s p i k)
    (d : Door A P Q f s p)
    (u : P.Valid a) (v : Q.Valid b)
    (e : p.pull ξ = η) (r : P.Recipe j ξ i)

def bag : Offer.Carry A r.offer (l.carry v e r).offer f s (fun x => P.Tests x ∧ Q.Tests x) where
  map := l.map
  base := l.base
  good := l.good
  lit := l.lit
  script := rfl
  subway := .of_tunnel l.square.choose_spec.1
  runs δ _ h _ _ ha hb := (l.atTest v e r d u h.1 h.2 δ).run ha hb
  reserved δ _ h := l.reserved v e r d u h.1 h.2 δ

end Pass

end WT.Post
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
