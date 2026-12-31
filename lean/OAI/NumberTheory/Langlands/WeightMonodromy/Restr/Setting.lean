module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Contacts
public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import OAI.NumberTheory.Langlands.FinPlace.Phase

/-!
# Setting for linear packets

Raw entropy input: an arithmetic system at all finite measured places and
a desk with interpolated marks agreeing with local rectangles, together
with the quantitative proxies. This is before linearization through
Gaussian restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

variable {K P : GField}

namespace Request

variable (r : Request K P)

/-- Restricted place (on all finite places). -/
def basePlace (v : FinPlace P) : FinPlace K :=
  v.restrict (GField.incl r.le)

/-- Requested phases at v. -/
abbrev phase (v : FinPlace P) := (r.basePlace v).phaseData

end Request

namespace Packet

open Fold Real

abbrev weights (P : GField) (v : FinPlace P) := v.toPlace.weight

/-- Ink in entropy arithmetic. -/
structure Press (r : Request K P) where
  R : AR (weights P)
  clock : R.Stationary
  rooms : R.Rooms clock
  desk : Desk R
  ink : Ink desk K r.anchor
  canvas (v : FinPlace P) : Canvas desk K r.anchor v
  star : FinPlace P

namespace Press

variable {r : Request K P} (s : Press r)

/-- Tile row. -/
abbrev tile (D) := s.desk.tile K r.anchor D

abbrev prism (D v) := (s.rooms v (s.tile D)).prism

/-- Qualitative laws. -/
structure Law : Prop where
  valid : r.Valid
  flat : s.R.Flat
  desk : s.desk.Law
  paint : s.ink.Good s.canvas
  canvas (v) : (s.canvas v).Law s.clock
  contact (v) : (s.canvas v).Contact v.p
  phase (v) : (s.canvas v).phase = r.phase v
  prime : s.star.p = r.anchor

structure Price (c : ℝ) : Prop where
  proxy : s.ink.Proxy c
  coarse : s.ink.CoarseProxy c
  leakage : s.ink.Leakage c (r.phase s.star)

/-- Specialization identities particularly for search and calibration. -/
structure Pitch : Prop where
  ramp {D} (v) {x} (h : (r.phase v).cost x ≤ D) :
    IsRamp (s.ink.stroke D x) x.mass
  wide {D} (v : FinPlace P) (hv : (FinPlace.ratEquiv.symm v.p).Unram K)
      (g : K.G) (b l w : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) (1/10))
      (hw : 0 < w) (h : w * logPrime v.p ≤ D) :
    let T := w * logPrime v.p * exp b
    let g' := ((r.basePlace v).arFrob ℚ)⁻¹ * g
    (s.prism D v).send ((s.ink.cue D (atom g b l w)).scale T) =
      (s.prism D v).send ((s.ink.cue D (atom g' (b + logPrime v.p) l w)).scale T)
  match_digit {D} (q : Nat.Primes) (w) (hw : 0 < w) (h : w ≤ D) :
    ∃ (x : StepProfile K.G) (v : FinPlace P),
      (∀ b g, x b g * logPrime r.anchor ≤ D) ∧
      IsRamp (s.ink.stroke D x) (K.d * w) ∧
      (s.prism D v).send ((s.ink.cue D x).scale w) =
        (s.prism D v).send ((Score.ramp (fun t => s.desk.digit K r.anchor D q (t*w))).scale w)

end Press

class PitchAPI : Prop where
  pitch {K P : GField} {r : Request K P} {s : Press r} : s.Law → s.Pitch

end Packet
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
