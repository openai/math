module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quay

/-!
# The single-station production seam

Before linking. Applies equally at an angle's corner.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Emission Supply Wall

class PierLaw : Prop where
  window [Serre.Available.{0}]
      {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
      {w : Wharf M} {v : Viewer M} {P : Counter S w.st.F}
      {D : Deposit w.st v P} :
    D.Window w → (∃ l, Daybreak w.st.U w.st.K w.st.F l) →
    Keystone (D.edict w) D.office ∧ P.FullBond (D.edict w) P.bill ∧
    (D.edict w).program.test.Rich D.orchard.dim
  opened [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
      {P : Counter S F} {H : Shell (x.wharf m U F) P} {d}
      {b : x.Buttons} {j : ℕ → ℕ} :
    H.Honest → x.Age U b j d F m → H.Opened H.dim
  pad [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
      {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
      {b : x.Buttons} {j : ℕ → ℕ} :
    D.Fits b j → (D.shell (x.wharf m U F)).Opened (F.light j) ∧
      D.berth.Paid ∧
      Gantry.Dawn (m.station U F) F.plainHead P.ledger.heading (x.viewer m) D.office

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
