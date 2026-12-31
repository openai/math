module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Tell
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Stripe
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
# On the fringe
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


abbrev Years.fringe (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F G : Face) (m : S.Records) :
    Scene.Stripe (orth F) (orth G) :=
  ⟨x.scene U F m, x.venue U c G m, (x.stage U).cast c F m G m⟩

namespace Glimpse

variable [DayLaw]

lemma sale (h : Glimpse F G) (a : x.Grown U p s F m) (b : x.Grown U p s G m) (c : Seal.Mode) :
    (x.stage U).Sale c F m G m 1 :=
  a.choose_spec.sale c b.choose_spec (.self m h.le h.slots)

lemma ready (h : Glimpse F G) (a : x.Grown U p s F m) (b : x.Grown U p s G m) (c : Seal.Mode) :
    (x.fringe U c F G m).Ready c (F.route G) :=
  let t := h.sale a b c
  ⟨t.source.ready, t.source.staffed, t.license, ⟨1, t.soldAt⟩⟩

variable [Price.InitialAPI] [BookLaw] [SealLaw]
variable (h : Glimpse F G) (l : (bareDepot K c).Law) (t : Tells K c)
include h l t

lemma incl {n r r'} (a : x.Incl U p s F m n r) (b : x.Incl U p s G m n r') :
    (x.fringe U c F G m).Move (x.fringe U c F G n) c (F.route G) r r'
      ((bareDepot K c).incl U x F m n) ((bareDepot K c).incl U x G m n) :=
  .checked (h.ready a.src b.src c) (h.ready a.tgt b.tgt c)
    (l.base.incl a) (l.base.incl b) (t.incl h a b)

lemma emit {n r r'} (a : k.Air p q s F m n r) (b : k.Air p q s G m n r') :
    (x.fringe U c F G m).Move (y.fringe V c F G n) c (F.route G) r r'
      ((bareDepot K c).emit k F m n) ((bareDepot K c).emit k G m n) :=
  .checked (h.ready a.src b.src c) (h.ready a.tgt b.tgt c)
    (l.air.passport a) (l.air.passport b) (t.emit h a b)

end Glimpse
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
