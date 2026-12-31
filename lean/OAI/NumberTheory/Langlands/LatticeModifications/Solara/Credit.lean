module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Denom
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Dolly
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Proxy

/-!
# Terminal visit receipt

The proxy salary is credited from widths at its **own palette**,
by combining two receipts. Exhibit the posting in terms of
measuring the **same state** on terminal visits.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
variable [W.Installed] [Payroll W]
  {c : Census} (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)] [Good (pt s.roster.k)]
  [WTProgram s.roster] [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  (G : Face)
  (t : Caliber s.g c) (mode : Seal.Mode)

def postAt (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    s.P.Posting s.P.pol G mode :=
  fun u =>
    postSalary s t mode C α u ∘
      (s.P.widthEntry s.P.pol mode G s.G u (s.P.terminal s.P.pol).data).obj

variable {s}
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]

/-- `hu` : the admissibility condition on u from Denom.termVisit. -/
lemma postAt_eq (d : Denom c s) {u : ℝ} (hu)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    postAt s G t mode C α u = (d.termVisit (H := u) hu).salaryAt G t mode C α := by
  unfold postAt
  rw [postSalary_H d hu]
  rfl

variable {G}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {b : U.Branch V} {w : J → ℝ} {i j : s.P.SeatPad U}

lemma postAt_credit (d : Denom c s) (cut : s.P.ProxyCut s.P.pol G s.G)
    (far : b.Far w) (hi : (s.P.patch I).Fits ⊤ G s.P.face i)
    (hj : (s.P.patch I).Fits ⊤ s.G s.P.face j) (le : i.tempo ≤ j.tempo)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    s.P.Credited s.P.pol G mode b w i
      (postAt s G t mode C α) (rankProxySalaryAt s G t mode b w i j C α) :=
  cut.credit far hi hj le (d.credited t mode far hj C α)

omit [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E] in
/-- Same-pad reduction. In use the pad will fit both palettes. -/
lemma same_salary (cut : s.P.ProxyCut s.P.pol G s.G)
    (hi : (s.P.patch I).Fits ⊤ G s.P.face i)
    (b : U.Branch V) (w : J → ℝ)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    rankProxySalaryAt s G t mode b w i i C α = rankSalaryAt s G t mode b w i C α := by
  change rankSalary s t mode b w i C α ∘ (s.P.rankProxy mode G s.G i i).obj = _
  rw [cut.self mode hi]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
