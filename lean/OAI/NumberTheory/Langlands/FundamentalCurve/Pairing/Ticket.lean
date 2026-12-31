module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Tally
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.TSym

/-! # Raw lifts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]

variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop) (m : Metering K)

open Filter Topology

/-- Raw lift entry, no costs condition. -/
def Offer (x : ℕ → K.TRaw b) (p : P) (z : (U.dec X).DSeq) : Prop :=
  ∃ (r : Reach U.ord X (U.dec X)) (s : U.ord.S) (ρ : P) (ε : ℕ → ℝ),
    0 ≤ ρ ∧ U.ord.Fits s ρ ∧ (∀ i, 0 < ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ i, ∃ E, Writes U.ord X F s (x i) p (ε i • ρ) E ∧ r.eval s E = z i

/-- Raw lift symbol. -/
def Ticket (t : (U.dec X).TSym) (p : P) (δ : (U.dec X).DSym) : Prop :=
  (∀ y, y ∈ (U.dec X).pb) ∧
  ∃ (s : F.HasSimple (U.dec X)), ∃ x z, Offer U X F x p z ∧
    (U.dec X).DOk z ∧
    (U.dec X).tsq (fun i => s.inscribe Symbol.realize (x i)) = t ∧
    (U.dec X).dsym z = δ

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
