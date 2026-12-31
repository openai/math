module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Burner
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.PivotCandle

/-!
# Budgeting a VP voucher with the clerk
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

variable {I : Type} {M : Machine I} {v : Viewer M}
    {s : PIT.Station I}
open Wall Keel Teller
variable {R : Roster} {S : Wall.Shape R}
    {Q : Counter S s.F} {q : Viewer M}
    {D : Deposit s q Q}
    {A : ℚ}
    {w : Qty} {b : ℚ}

/-- Vertical cut. -/
abbrev vertical (D : Deposit s q Q) (L : ℚ →+ Q.Yaw) (u : ℚ) :
    Bool → Plate q.lamp :=
  D.office.duo.cut (L u)

/-- Voucher budget. -/
structure Recess (d : ℕ) (D : Deposit s q Q) (w : Qty) (ψ : Q.Yaw) (a : Baton M) : Prop where
  has {n : ℕ} : d < n →
    ∀ {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P},
      a.Paid s w f → Voucher s D.teller.schedule w ψ f

/-- Bare payment criterion for authorized motions. -/
def Cashes (v : Viewer M) (D : Deposit s q Q) :=
  ∀ w, ∀ {n : ℕ} {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P},
    Voucher s D.teller.schedule w 0 f →
      RunsFee s s.Open (bareOffice s.F v).duo (bareHead s.F) w 0
        (fun j => Op.ofStep (f j))

lemma from_coffer {p : Promoter v} {Q : Counter S p.s.F} {D : Deposit p.s q Q}
    (g : D.Posted) (low : D.orchard.dim ≤ p.d)
    (licensed : D.teller.schedule.Licensed p.s Q.ledger.heading D.office)
    (rates : D.office.duo.Rates p.s Q.ledger.heading)
    (bare : Cashes v D)
    {L : ℚ →+ Q.Yaw} (live : Q.ledger.live w (L b))
    (aim : p.lights → XP.AimsAt p.s.F A L Q.ledger.heading)
    (lit : p.lights → XP.Live p.s.F A w b) :
    ∃ a, Budget p A (vertical D L) w b a ∧ Recess p.d D w (L b) a := by
  obtain ⟨a,st,h⟩ := g.breathes live
  refine ⟨a,⟨st,?_⟩,⟨fun n => h (low.trans_lt n)⟩⟩
  intro n nd Y P f pay
  have v := h (low.trans_lt nd) pay
  refine ⟨fun z => bare w ?_,fun li => ?_⟩
  · rwa [z,map_zero] at v
  · exact (aim li).runs rates (lit li) (licensed _ f v.setup v.authorized)
