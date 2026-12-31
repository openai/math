module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Parade.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Mist
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Yew
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.PlaneLaw

/-!
The lower/arc part of joint price economics.

This API concerns one fleet (and setup). Given actual joint badges,
it supplies:
* endpoint displacement and pressure convexity,
* the initial pressure bite at possibly short depth,
* four price implication principles.

Annual statements here are uniform in all occurrences inside
each era, after the fees (including yaw, mask, etc.) are fixed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Supply Custodian Worth PIT

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}

/-- Hill of airspace (definitionally the same data). -/
abbrev shore {l : S.Scope q} {s : Spire l} (a : Airspace s) : Iris.Hill l :=
  ⟨s.q, a.balanced, a.fan.depths 1⟩

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K}

section data

variable {l : S.Scope q} {H : Fleet R q} {y : ℕ → S.QuakeShape}
  {t : Terrain l y} {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
  {b : Books h.gears} (P : Parade H t b)

structure Goods : Prop where
  cone {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
      {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair} :
    P.Display r D z → e.Valid → Worth.Cone r D e z
  bite {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
      {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair} {paint} :
    P.Display r D z → Turn t r.F e paint → Worth.Bite r D e paint z
  beats {s : Spire l} {a : Airspace s}
      {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair} :
    P.Display r D z → a.Valid → Mist D r.F z (shore a).Beats
  yew {s : Spire l} {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair} :
    P.Display r D z → (a : Airspace s) → a.Valid → YewLaw r D z
  pledge {s : Spire l} {a : Airspace s}
      {U : UFrame I} {D : Deck U} {z : Booklet h b s.q.Pair} {f : Face}
      (side : Bool) (stays : s.Stays t.venue) :
    P.Prints f {s.slot side} (fun e => stays.single side (by simp [e])) z →
    P.Ready D → a.Valid →
    ∀ c, c.Finite → ∃ r : ℝ, 0 < r ∧ Mist D f z ((shore a).Pledge c r)
  plane {s : Spire l} {r : PIT.Station I} {D : Deck r.U} {z : Booklet h b s.Pair} :
    P.Display r D z → s.Balanced → s.Sane → PlaneLaw r D z

end data

structure Stock (H : Fleet R q) (l : S.Scope q) : Prop where
  goods {y : ℕ → S.QuakeShape} {t : Terrain l y} {I : Type}
      {M : Machine I} {p : Lamps M} {h : Holders p}
      {b : Books h.gears} (P : Parade H t b) : Goods P

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
