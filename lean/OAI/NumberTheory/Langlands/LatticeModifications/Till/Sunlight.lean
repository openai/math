module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Radiance
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Correspond
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.LeagueWard
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Scalar
import OAI.NumberTheory.Langlands.BookUtil

/-!
# Enhanced readings of Merger marks

Through a width limit, enhanced marks and enhanced endomorphisms of
the identity lift (along the span through the prequotient).
To recognize the same marking pointwise as in Recovery,
we use uniqueness up to pointwise post-isomorphism of traced marks.
Thus the Ward condition (invertibility) agrees too.

In particular, suppose that on the paid venue in each row there is an
enhanced endomorphism of the identity, agreeing pointwise in this sense
with the marking at some fixed cost. Both the agreement and, when
this cost is scalar, the resulting Ward test are available in the limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till
set_option backward.isDefEq.lazyProjDelta false -- for performance
open Lab CategoryTheory Collapse Collapse.Mark _root_.Filter
open scoped NNRat

variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    (U : UFrame I) (T : I → Till d) [Module ℚ≥0 d.desk.E]

/-- Reading rules for a family of paid venues. -/
structure Sunlight : Prop where
  marked (e) :
    ∃ m, Gathers (hall U T).bup (fun i => (T i).mark e) m
  radiates (s : ∀ i, EndId (T i).home.C) : ∃ u, Radiates (hall U T).bup s u
  matches_arrow {e m} : Lift U T e m → (arrow U T e).Correspond m
  all_costs {e X} : (arrow U T d.desk.top).Ward X → (arrow U T e).Ward X
  test {p : ℚ≥0} (hp : 0 < p) (X) :
    (arrow U T (p • d.desk.top)).Ward X ↔ (arrow U T d.desk.top).Ward X

/-- An enhanced endomorphism of the identity in Merger at cost e,
descending from those in the rows. -/
structure Daylight (e : d.desk.E) (s : ∀ i, EndId (T i).home.C) (u : EndId (merger U T).C) :
    Prop where
  radiates : Radiates (hall U T).bup s u
  lifted : Lift U T e (centralMark u)

variable {U T}

theorem League.sunlight [BookLaw] [Price.InitialAPI] {dim} (h : League U T dim) :
    Sunlight U T := by
  have z := h.crew.stock.inPrint
  refine ⟨fun e => exists_gathers z.valid ((h.runs e).admits z),
    exists_radiates z.valid, ?_, fun w => h.ward_all w _, h.ward_scalar⟩
  intro e m l
  refine Trace.correspond (h.lift e) l z.valid ?_
  let := z.valid.pre_stable
  exact ⟨this, (hall U T).bup.q.exact,
    fun x j => z.valid.verdier.isZero_iff.mpr (z.thin x j)⟩

namespace Sunlight
variable (h : Sunlight U T)
include h

theorem daylight {e} {s : ∀ i, EndId (T i).home.C}
    (w : ∀ᶠ i in U.f, ((T i).mark e).Correspond (centralMark (s i))) :
    ∃ u, Daylight U T e s u := by
  obtain ⟨u, r⟩ := h.radiates s
  exact ⟨u, r, r.gathers.trace.of_correspond w⟩

theorem ward_lift {e m} (l : Lift U T e m) (X) :
    m.Ward X ↔ (arrow U T e).Ward X := by
  obtain ⟨i, b⟩ := h.matches_arrow l X
  unfold Ward
  constructor
  · rw [← (Iso.comp_inv_eq i).mpr b.symm]
    intro
    infer_instance
  · rw [← b]
    intro
    infer_instance

theorem ward_daylight {p : ℚ≥0} (hp : 0 < p) {s u}
    (l : Daylight U T (p • d.desk.top) s u) (X) :
    (arrow U T d.desk.top).Ward X ↔ IsIso (DG.atV u X) :=
  (h.test hp X).symm.trans (h.ward_lift l.lifted X).symm

end Sunlight
end OAI.NumberTheory.Langlands.LatticeModifications.Till
