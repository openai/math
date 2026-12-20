/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Gentle
public import OAI.NumberTheory.RankCircuits.Harp.Portrait
public import OAI.NumberTheory.RankCircuits.Harp.Peep
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Responsive

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

variable {I : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}

/-- Resonance: query pool regime with responsiveness for all valid queries. -/
structure Resonates (g : Scale) (P : Pool z.E I) (X : z.Z.Pt) : Prop where
  ready : P.Ready g
  gentle : z.Gentle X
  fits : X.Fits g
  plays {u : Query z.E I} : P.Valid g u → Loss.Responsive g z.sounds (z.plunk P u) X

/-- Setup for sharp optimization. -/
structure Venue (g : Scale) (Z : Pin → z.Z.Pt) : Prop where
  studio : Loss.Studio g z.sounds Z
  gentle : ∀ i, z.Gentle (Z i)

/-- Aggregate load of all pool axes. -/
def poolLoad [topS.Small I] (P : Pool z.E I) : Loss z.Z :=
  Loss.rsum (fun i => z.plunk P (P.pegs i))

@[legal] theorem legal_poolLoad [topS.Small I] : Legal (z.poolLoad (I:=I)) := by
  unfold poolLoad; legal

-- Even before readiness axes are priced.
theorem mute_pegs (P : Pool z.E I) (i) :
    Loss.Mute z.sounds (z.plunk P (P.pegs i)) := by
  rw [plunk,pegs_apply,peg_test]
  exact z.mute_peep _ (priced_basic _ _) _

theorem mute_poolLoad [topS.Small I] (P : Pool z.E I) :
    Loss.Mute z.sounds (z.poolLoad P) :=
  .rsum (z.mute_pegs P)

theorem Venue.prox {z : Archive} [z.Ukulele] {Z : Pin → z.Z.Pt} {L}
    (s : z.Venue g Z) (m : Loss.Mute z.sounds L) (w) :
    z.Gentle (L.prox w Z) := Mellow.prox m w s.gentle

/-- Resonance at concert pitch: all axes literal; test only
literal queries. -/
structure Sounding (g : Scale) (P : Pool z.E I) (X : z.Z.Pt) : Prop where
  pitch : P.ConcertPitch g
  gentle : z.Gentle X
  fits : X.Fits g
  plays {u : Query z.E I} : P.Clear g u → Loss.Responsive g z.sounds (z.plunk P u) X

/-- Local comparison law. -/
def ConcertLaw (g : Scale) (P : Pool z.E I) (X : z.Z.Pt) : Prop :=
  ∀ {A B : NSA.Obj.{0}} {a c d e}
    [topS.Small A] [topS.Small B] [HFinite A] [HFinite B],
    P.Bright (A:=A) g a c →
    P.Bright (A:=B) g d e →
    (∀ b i j, P.gram a c b i j =ₐ[g.v] P.gram d e b i j) →
    z.yieldSum P X a c =ₐ[g.v] z.yieldSum P X d e

/-- Play plus weak prox exposure guarantee (at a nearby point). -/
def Disclosed (g : Scale) (Z : Pin → z.Z.Pt) (L : Loss z.Z) (w : Weights) (M : Loss z.Z) : Prop :=
  Loss.Responsive g z.sounds M (L.prox w Z) ∧
    ∃ T, Loss.Exposed g z.sounds L T ∧ Loss.Exposed g z.sounds M T ∧
      (T.prox w Z).Near g (L.prox w Z)

/-- Literal resonance engine **contract**;
kept separate for downstream bootstrapping.
See `OAI.NumberTheory.RankCircuits.Harp.Pitch` for proof. -/
class PitchEngine : Prop where
  compare {I : NSA.Obj.{0}} {g : Scale} {P : Pool z.E I} {X : z.Z.Pt} :
    z.Sounding (I:=I) g P X → z.ConcertLaw g P X
  disclose {I : NSA.Obj.{0}} [topS.Small I] {g : Scale} {P : Pool z.E I} {Z : Pin → z.Z.Pt} {L : Loss z.Z} :
    z.Venue g Z → P.ConcertPitch g →
    Loss.Exposed g z.sounds (z.poolLoad P) L →
    ∀ w {u}, P.Clear g u → z.Disclosed g Z L w (z.plunk P u)

variable {z}

theorem Venue.fits (s : z.Venue g Z) (L : Loss z.Z) (w) : (L.prox w Z).Fits g :=
  let ⟨_,_,m,b⟩ := s.studio.box
  ⟨_,m,(L.stable w).box Z b⟩

variable [z.PitchEngine]

theorem Sounding.law (r : z.Sounding g P X) : z.ConcertLaw g P X :=
  PitchEngine.compare r

theorem Venue.sounding [topS.Small I] (s : z.Venue g Z) (r : P.ConcertPitch g)
    (e : Loss.Exposed g z.sounds (z.poolLoad P) L) (w) :
    z.Sounding g P (L.prox w Z) :=
  ⟨r,s.prox e.big w,s.fits _ _,fun c => (PitchEngine.disclose s r e w c).1⟩

end OAI.NumberTheory.RankCircuits.Archive
