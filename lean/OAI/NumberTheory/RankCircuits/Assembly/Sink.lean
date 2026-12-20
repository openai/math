/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Championship
public import OAI.NumberTheory.RankCircuits.Assembly.Airport
public import OAI.NumberTheory.RankCircuits.Echo.Audible
public import OAI.NumberTheory.RankCircuits.Por.Motion
public import OAI.NumberTheory.RankCircuits.Pas.Long
public import OAI.NumberTheory.RankCircuits.Pas.Pulse

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open SQ Eng Collision Filter

variable [Soundness] [Tight] [PassagePlus] [Engine]

/-- Choose the reference games and tracks simultaneously; deduce the layout bounds. -/
theorem Cab.airBudget (F : Cab z) (r : F.Lit) (c : F.Choreography)
    (b : Ballet.Theorem) :
    AirBudget z := by
  intro G
  have : Setup.Resonance := Setup.resonance

  obtain ⟨ξ,w,por⟩ := (Strip.strut_slow.and (Por.motion (sharp_air z) r F.pulse)).exists

  obtain ⟨ε,v,⟨_,⟨t⟩⟩,fr,h,hv,flight,k,_,games⟩ := (Strip.strut_slow.and
    (por.and ((r.freight G).and ((r.hoard G 0).and ((r.hoard G G.v).and
      (r.flight.and (r.stadium G b c))))))).exists

  let M : Compass F ξ ε := ⟨by trop only [w], by trop only [v], sharp_air z, t⟩
  have u : Por.Span F ξ ε := ⟨by trop only [w], by trop only [v]⟩

  obtain ⟨K,l⟩ := Clutch.launch v.1 fr h (flight.tow v hv h) games
  exact ⟨M.tracks,1024*K,by linarith only [l.big], l.budget M _ u (Or.inl rfl),
    l.budget M _ u (Or.inr rfl)⟩
