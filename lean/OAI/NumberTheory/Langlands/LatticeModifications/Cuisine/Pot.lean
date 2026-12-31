module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Bonanza
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Recipe.Bonus
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Booking
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Plains
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler

/-!
# Paid renewal contract

Strait, one paid axis. Its EP credits are the peels of the unilateral
high salads. Wide geometry with hub fee margin.

`Jackpot`: earned both ways. Wage earns the invoice, and has renewal
both on the paid axis (full aperture) and the other axis (bare movement).
This gives receipt and reading rights on both axes and orientations.
Propagate by two-axis bids and invoice matching.

Initial activation via slot sprints: their movement batons pay for
fresh flights. Also the seats (values, credits, edges) and invoice
uniformity are available before activation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
open PIT Supply Stereo Emission Tide

section

variable {I : Type} {M : Machine I} [Serre.Available.{0}] {Z : Type}
  [GeneralizedBooleanAlgebra Z]
variable (s : Station I) (v : Viewer M) (w : Wage s.U v.lamp Z)

def Wage.Lasts (r : Cuisine.Route M) :=
  ∀ k, w.Renews s v r k

structure Jackpot (fee : Qty → ℚ → Z → ℝ) (first second : Cuisine.Route M) : Prop where
  charges : Wage.Charges s w fee
  first : w.Lasts s v first
  second : w.Lasts s v second

end

namespace PaidPlan

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}
variable {U : UFrame I} (m : T.Records)
variable (H : Face) (wide : Qty → Prop) {F G : Face}
variable (p : Bay F) (q : Bay G) (τ : XP.Narrow x) (k : ℚ)

abbrev first (U : UFrame I) (F : Face) :=
  wet (m.station U F) (τ.office F k m) k

abbrev second (x : Years K T) (U : UFrame I) (G : Face) :=
  dry (m.station U G) (x.viewer m)


variable [Serre.Available.{0}] {Z : Type}
variable (r : Recipe U (x.lamp m) Z)

/-- Defeq the salary of this axis. -/
abbrev wage : Wage U (x.lamp m) Z :=
  r.bonus wide p k (fun b => ((τ.office F k m).duo.hi b).salad U)

variable [GeneralizedBooleanAlgebra Z]

abbrev Earned (G : Face) (fee : Qty → ℚ → Z → ℝ) :=
  Jackpot (m.station U H) (x.viewer m) (wage m wide p τ k r)
    fee (first m τ k U F) (second m x U G)

structure Plan : Prop where
  seats : Wage.Seats (m.station U H) (wage m wide p τ k r)
  uniform : Wage.Uniform (m.station U H) (wage m wide p τ k r)
  wet :
    Wage.Bids (m.station U H) (x.viewer m) (wage m wide p τ k r) (first m τ k U F) →
    Wage.Lasts (m.station U H) (x.viewer m) (wage m wide p τ k r) (first m τ k U F)
  dry :
    Wage.Bids (m.station U H) (x.viewer m) (wage m wide p τ k r) (second m x U G) →
    Wage.Lasts (m.station U H) (x.viewer m) (wage m wide p τ k r) (second m x U G)
  wet_read {t y a v n c l}
    {g : (m.station U F).Fork (m.station U G) (m.station U H)} :
    Wage.Lasts (m.station U H) (x.viewer m) (wage m wide p τ k r) (first m τ k U F) →
    Stamp.Normal t (m.station U F) →
    q.Wide y → Swell (x.machine m) (m.station U G) y a v n c →
    g.Sync t.mark n l →
    ∀ d, Wage.Honest (x.viewer m) (wage m wide p τ k r) (.pair d y a) id
      (τ.decree U F k m) t
  dry_read {t y b a v n c l}
    {g : (m.station U G).Fork (m.station U F) (m.station U H)} :
    Wage.Lasts (m.station U H) (x.viewer m) (wage m wide p τ k r) (second m x U G) →
    Stamp.Normal t (m.station U G) →
    Aim p.Wide p k y b → Swell (x.machine m) (m.station U F) y a v n c →
    g.Sync t.mark n l →
    ∀ d, Wage.Honest (x.viewer m) (wage m wide p τ k r) (.pair d y a) (fun _ => b)
      (x.edict m U G) t
  spring {post : Post (x.machine m)} {l fee} {cues : Spot r} {d e} :
    post.Real (m.station U H) → post.Reserves (m.station U H) l →
    Wage.Smooth (wage m wide p τ k r) fee →
    Wage.Offer (wage m wide p τ k r) post cues fee →
    Wage.SprintTerms (wage m wide p τ k r) post cues (m.station U F) (first m τ k U F) d →
    Wage.SprintTerms (wage m wide p τ k r) post cues (m.station U G) (second m x U G) e →
    Earned m H wide p τ k r G fee ∧ Wage.Matches (wage m wide p τ k r) post cues

end PaidPlan

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
open PIT Supply Stereo Emission Tide

class Pot [Serre.Available.{0}] : Prop where
  plan {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} {x : Years K T}
    {U : UFrame I} {buttons : x.Buttons} {s : ℕ → ℕ} {m : T.Records}
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (x.lamp m) Z}
    {u : Twin} {wide : Qty → Prop} {F G : Face} {p : Bay F} {q : Bay G}
    {τ : XP.Narrow x} {k : ℚ} :
    Tide.Ready U buttons s u m → Avenue u.face wide p q →
    Live (m.station U u.face) r wide → Switching (m.station U u.face) u r wide →
    (∃ d, τ.Funds U F k m buttons s d) →
    PaidPlan.Plan m u.face wide p q τ k r

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
