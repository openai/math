module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Store
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Splice.Snap

/-!
# Certificate at a head: silver box office
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
open Wall AG AG.Space Mandate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]

variable [Orientation l.ground.k] [ChainOrientation p l.ground.k S.n S.Emb]
  [TileOrientation p l.ground.k S.n S.Emb]

/-- Box office credentials plus splice authority at this head. -/
structure Landlord (H : Head P) (f : (shape H).Flare) (k : f.base.Chronicle) : Prop where
  store : Store H f k 1
  aperture : k.market.aperture = 1 / 4
  splice : k.market.Splice H.D.A () 1 f.base

end OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice
