module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Alloy
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Month
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Stationery

/-!
# Sales, independent of width bids

Schedules are for a plot, not yet a pairing, even though they can
be used to define appointments at **any** jubilee within that plot
using the same frame. We will issue the appointment wage for
all such schedules. This lets the user choose one (e.g.,
before staffing or when coordinating different widths and unary
appointments) or even coordinate schedules across frames if needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

open PIT Peak Ministry

variable {I : Type} {M : Machine I}

/-- Schedule of sales from the plot and permitted by the ministry. -/
def Plot.Sold (q : Plot P) (r : Cab M P) {R : Turret}
    (f : Frame q.Ω R) (u : R.Pick → q.e.O.Sale) : Prop :=
  ∀ k, q.σ.Selected (u k) ∧ (q.Q r).Permits P.feather.paint f k (u k)

namespace Jubilee

variable (j : Jubilee P) (r : Cab M P)

abbrev Menu := j.R.Pick → j.e.O.Sale

abbrev appointment (z : Job M) (u : j.Menu) :
    Arena.Appointment (j.envelope r z) :=
  (j.Q r).appointment (v := j.arena r z) P.feather.paint j.frame j.prices u

lemma tiler [Bunker.EstateAPI l.ground] (o : j.Outlook)
    {u : j.Menu} (s : j.Sold r j.frame u) (k) :
    (j.prices.reprice (u k)).Tiler := by
  have w := (s k).1
  generalize u k = t at w ⊢
  obtain ⟨_,v,rfl⟩ := w
  exact o.sound.tiler v.toBalanced _ _ _

end Jubilee
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
