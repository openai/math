module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ClipLaw.Clip
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flier
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.BookUtil
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.Ringing.LoopWalk
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Illumination from acceleration service -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG Lab
variable [Price.InitialAPI] [BookLaw]

lemma projects_cat {I : Type} {U : UFrame I} [U.CI] [Serre.Available.{0}]
    {f : Starlight} {F} {m} {O : Objective (f.years I) U F m}
    [Finite O.ι] {d} (b : O.venue.P.Bench d)
    {δ : O.Acc} (p : O.venue.Passport O.later.book (.id _) 1 δ)
    (z) (hz : z ∈ O.L.tube) :
    ProjectsForward δ (O.venue.P.price z) := by
  have s := Catalog.family_stock (U := U) (A := fun _ => O.venue) (.of_forall fun _ => b)
  have a := s.inPrint
  refine ⟨a.family_matches hz, ?_⟩
  erw [← a.family_price hz]
  exact (p.open_quotes hz).display b a.bench hz hz δ.exact


variable [Theme.GrowLaw] [BareLaw] [CoreLaw] [ClipLaw]
variable [Stock.StepLaw] [Law.Calc] [Law.PortCriterion] [TipLaw] [BUP.Law]

lemma timeLaw (pw : ∀ [Serre.Available.{0}], PowerAPI) : TimeLaw where
  accelerates := by
    intro I _ _ f U A p s F G i c h ring hi b
    have : PowerAPI := pw
    have := ring.ci
    have age := ring.once.grown hi
    have ben : (f.bare U F i.data c).venue.P.Bench (F.light s) :=
      (bareLaw f.K c).base.bench age
    have : Finite (f.bare U F i.data c).ι := inferInstanceAs (Finite F)
    obtain ⟨d,v⟩ := age
    have bank : f.T.Bank f.regionSeed := v.scenery.regionSeed.exists.choose_spec
    intro e0
    refine Trailer.tomorrow ?_ h bank ?_ ?_
    · intro e k r a u
      exact ClipLaw.trailer h ring hi b k r u
    · exact ((CoreLaw.day (f := f) h.inert v c).movie b).lively
    · refine projects_cat ben ?_
      exact ring.passport (bareLaw f.K c) hi

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
