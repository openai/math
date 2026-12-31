module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw

/-!
# The bare depot service

Specification assumption. One canonical bare depot for each mode;
entry isomorphisms promised in direct mode.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

structure BareService (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : Prop
    extends (bareDepot K c).Law where
  emits {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
      {p q s F m n r} :
    k.Air p q s F m n r →
    (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r
      ((bareDepot K c).emit k F m n)
  replayed {I J : Type} {S : Theme I} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {f : V.Reindex U} {p s F m} :
    x.Again f p s F m →
    (x.scene U F m).Points c ((x.pull f).venue V c F (m.pull f)) (.id _)
      (x.recast c f F m) 1 ((bareDepot K c).echo x f F m)
  sampled {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
      {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m} :
    x.Choir π p s F m →
    (x.clips π F m).Emulates (eff := F.plainHead.eff) (x.venue U c F m) (x.repeatBook π F m c)
      ((x.scene U F m).gen c) (x.clipRows π F m c) ((bareDepot K c).scan x π F m)

class BareLaw : Prop where
  valid [Serre.Available.{0}] (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : BareService K c

lemma bareLaw [BareLaw] (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : (bareDepot K c).Law :=
  (BareLaw.valid K c).toLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
