module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye
public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide

/-!
# Width strike criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye

open Probe Lab

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {x : Bullseye M D ι}
    [Serre.Available.{0}]

/-- One common abacus witnesses both editions on a stencil entering and covering
the venue. No hypothesis that all packets admit a counterpart. -/
def Sight (m n : x.Copy) (L : Lab ι) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (d : σ → ℕ) (s : Stencil σ ι)
    (a : Abacus M D (Line ℚ d)) (u : ℝ),
  s.Covers L ∧ s.route.Enters (orthant σ) x.head.cone ∧
  a.Valid m.bill s u (.id _) ∧ a.Valid n.bill s u (.id _)

/-- Resize between the paid stations.
Requires two full Prints as input, the telescoping property on leases (local at
live grades), and a common abacus. -/
class StrikeAPI : Prop where
  widen [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {x : Bullseye M D ι} {m n : x.Copy} {L : Lab ι} {b c : ℕ} {r : ℝ} :
    Print m L b → Print n L c →
    0 < r → Expands m n r → Sight m n L →
    ∀ k, ((m.bill.scene L).bedplate k).Widens ((n.bill.scene L).bedplate k) r

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye
