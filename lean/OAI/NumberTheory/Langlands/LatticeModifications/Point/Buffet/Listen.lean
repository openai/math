module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chant
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Picnic

/-!
# Roasting a thermal artifact

Needed wage guarantee on an era's surface, and output.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet

open Wall Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  (b : Buffet) (p : Pantry A)
  {Z C E : Type*} [TopologicalSpace Z]
  [Lattice C] [Ranked C] [Lowers C] [OrderBot C]
  [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
  (F : Surface Z C) (G : Surface Z E)

/-- Surface wage warranty through the cap. -/
structure Warranty (D : Set Z) (harvest u : ℝ)
    {Y : A.Rig} (e : p.X.Arrow Y) (f : Queue Y.farm Z) : Prop where
  detailed : (p.album.crop Y).Detailed
  dim : (p.album.crop Y).dim = S.dim
  harvest : p.σ * (p.album.crop Y).gross (e.chime (b.whole p)) = harvest
  full : PaidTip (feastWard (p.album.crop Y) A.depth p.σ f (e.chime (b.whole p)))
    F D (b.ceiling u)
  reserve : PaidTip (feastWard (p.album.crop Y) A.depth p.σ f (e.chime (b.reserve p)))
    G D (b.ceiling u)

def Nourished {J : Type*} [Fintype J] (harvest loss ρ : ℝ) (r : Roast Z (Option J)) : Prop :=
  ∃ n, r.Served F G none b.δ (b.ask ρ) (b.cold ρ) (b.ceiling ρ) (b.floor ρ) n ∧
    discount b.n b.δ * ((1-b.δ)^b.n * harvest-loss) ≤ ∑ j, n j

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
