module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CashierSample

/-!
# Vertical widening squares
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Lab Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {c : Seal.Mode}


structure Glimpse (F G : Face) : Prop where
  le : F ⊆ G
  slots : F.slots = G.slots

structure Tells (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : Prop where
  incl {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
      {p s F G m n r r'} :
    Glimpse F G → x.Incl U p s F m n r → x.Incl U p s G m n r' →
      (x.scene U F m).CheckAcross c ((x.stage U).cast c F m G m)
        (x.scene U F n) c ((x.stage U).cast c F n G n)
        ((bareDepot K c).incl U x F m n) ((bareDepot K c).incl U x G m n)
  emit {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
      {p q s F G m n r r'} :
    Glimpse F G → k.Air p q s F m n r → k.Air p q s G m n r' →
      (x.scene U F m).CheckAcross c ((x.stage U).cast c F m G m)
        (y.scene V F n) c ((y.stage V).cast c F n G n)
        ((bareDepot K c).emit k F m n) ((bareDepot K c).emit k G m n)
  scan {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S}
      {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {π : (W.bind Z).Reindex U}
      {p s F G m} :
    Glimpse F G → x.Choir π p s F m → x.Choir π p s G m →
      (x.scene U F m).CheckAcrossSample c ((x.stage U).cast c F m G m) W
        (fun i => (x.pull (π.piece i)).scene (Z i) F (m.pull (π.piece i))) c
        (fun i => (x.pull (π.piece i)).venue (Z i) c G (m.pull (π.piece i)))
        (fun i => ((x.pull (π.piece i)).stage (Z i)).cast c F (m.pull (π.piece i)) G (m.pull (π.piece i)))
        ((bareDepot K c).scan x π F m) ((bareDepot K c).scan x π G m)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
