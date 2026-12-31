module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WidenBare
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Spans.Next
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Resize at two widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT ArithmeticShtukas.Galley _root_.CategoryTheory
open scoped Ac

namespace PairYears

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {P : PairYears K S} {U : UFrame I} {a b : P.yr.Layouts} {r : ℝ}

abbrev redress (P : PairYears K S) (a : P.yr.Layouts) : PairYears K S :=
  ⟨P.yr.resize a, P.lamp⟩

theorem Spans.redress (h : P.Spans U r) (a : P.yr.Layouts) :
    (P.redress a).Spans U r := h

private theorem growWide (w : P.yr.Growth U a b) : P.wide.Growth U a b :=
  ⟨w.roles,w.region,w.common⟩

variable [Serre.Available.{0}] [SpanLaw] [DayLaw] [SealLaw]
  {p : P.yr.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} {ν : ∀ i, (P.yr i).bench.S.Move}
  (h : P.Spans U r) (i : (P.redress a).Both U p s F m)
  (j : (P.redress b).Both U p s F m)

include h i j

theorem Spans.enlarge [EnlargeLaw] (w : P.yr.Growth U a b) (c : Seal.Mode) :
    CommSq ((P.redress a).widen U c F m)
      (P.yr.enlarge U a b c F m) (P.wide.enlarge U a b c F m)
      ((P.redress b).widen U c F m) := by
  have x := EnlargeLaw.points ⟨w,i.yr,j.yr⟩ c
  have y := EnlargeLaw.points ⟨growWide w,i.wide,j.wide⟩ c
  exact ⟨((h.redress a).bracket i c).square ((h.redress b).bracket j c)
    (Lab.Chart.admits _ (Lab.Route.enters_id _)) x.toPassport y.toPassport
    ((w.includes F m).seeds _) x.gen y.gen⟩

theorem Spans.shrink [ShrinkLaw] (w : P.yr.Shrinkage U a b)
    (f : P.yr.FitsBack U a b ν) (c : Seal.Mode) :
    CommSq ((P.redress b).widen U c F m)
      (P.yr.shrink U a b c F m ν) (P.wide.shrink U a b c F m ν)
      ((P.redress a).widen U c F m) := by
  have x := (ShrinkLaw.valid ⟨w,i.yr,j.yr,f⟩ c).points
  have y := (ShrinkLaw.valid ⟨⟨growWide w.toGrowth,w.back⟩,i.wide,j.wide,f⟩ c).points
  exact ⟨((h.redress b).bracket j c).square ((h.redress a).bracket i c)
    (Lab.Chart.admits _ (Lab.Route.enters_id _)) x.toPassport y.toPassport
    ((w.twirls f F m).seeds _) x.gen y.gen⟩

end PairYears
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
