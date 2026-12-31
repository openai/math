module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayKit.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.Third.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.SessionClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Third.EconomyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Third.Actual

/-! The supplement on any festival as in the pressure theorem. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third
open ArithmeticIntersections Arith PressureRoots

variable [DayKit] {B : Base} [B.Valid] [SlopeTensor B.R]
  {P : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B P R}

public theorem thirdChart (h : f.Headliner)
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    (hs : S.Strong p) (l : S.Scope p) :
    Supplement (studio S f p) l := by
  obtain ⟨cen, ⟨enc⟩, sweep⟩ := sessions h S p
  let := cen
  have := haveTrajectory
  refine actual (economy (h.ready p).rigorous sweep hs l) ?_ enc (fun hr => Duration.bridge h hr)
  exact fun _ g => ⟨g.legal, g.tags, g.legal.orders, g.orders⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Third
