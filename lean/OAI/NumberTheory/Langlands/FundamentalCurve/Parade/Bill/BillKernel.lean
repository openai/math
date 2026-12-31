module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSlope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ED.Width.WidthBlock
import OAI.NumberTheory.Langlands.ED.Scalar.VHRank
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeRates
import OAI.NumberTheory.Langlands.ED.BoxBasic
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ED.DomainBasic

/-! # Cost inequality from the slot kernel -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Parade

open ArithmeticIntersections ED
open scoped Ac
open Arith

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {d e : Type} [Fintype d] [Fintype e]
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d} {D : Set (Width d)} {w : ℝ}
variable {A : Diagram e R.B} {f : Profile G}
variable [SetupPricesAPI] [RatesAPI]
variable [EvalSlopeAPI] [DeviationAPI]

/-- At a pure cross width, the degree of the tape product is bounded
by the slot cost plus the degree change in the bill. -/
theorem Bill.kernel {U : Width (d ⊕ e)} {a}
    (v : F.Bill l m s D w A U f a)
    (ha : s.Horizontal A)
    {r} (hr : IsScore r) (firm : ∀ V, Bundle.Firm (R := R) (A V) (r V))
    (hc : LowerSemicontinuous f)
    (u : U.corner Sum.inl = 0) (u' : U.corner Sum.inr = 0) :
    bdeg (s.prod (F.domain w) Set.univ (F.T w) A U) ≤ l.slotCost f + a := by
  obtain ⟨x,h,Y,hy,eq⟩ := v
  let := h.setup.ambient
  have cu : U.corner Sum.inl ∈ D := u.symm ▸ h.zero
  have rank : brank (A 0) = 1 := (firm 0).rank
  have b := ha.family h.scalar
  have tape : s.Family (F.domain w) (F.T w) :=
    ⟨h.scalar, h.valid.score.upper ⟨_, h.sub h.zero⟩, h.valid.tape ⟨_, h.sub h.zero⟩⟩
  have box := tape.isBox b
  have hx := box.mono h.upper.domain .univ h.sub (Set.subset_univ _)
  apply le_trans <| Renewal.kernel_degree h.scalar.effective h.upper hx hy h.natural h.epic
    (t := -f.moment)
    (fun W hw => EvalSlopeAPI.law (h.run W) (h.ok' hw) hc (h.sub hw).le)
    hr firm (h.upper.joint_right_univ.mpr cu)
  have rx : brank (x.diagram 0) = f.mass := h.rank h.zero
  rw [tape.brank_box (h.sub h.zero) b box (h.sub cu), h.family.brank_box h.zero b hy cu, u, u',
    hr.zero, rank, rx, eq, h.degree h.zero, h.valid.rank (h.sub h.zero).le]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.Parade
