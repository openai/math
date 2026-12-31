module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Low
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.SeedPrice
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Approx
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Small

/-!
# Obtaining rational prefix cuts with a degree bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


private lemma closed_ballot {R : Arith} [R.Coherent] {A : R.Bundle}
    (X : A.Cut) (B : ℝ)
    (approx : ∀ ε > (0 : ℝ), ∃ Y, A.Rational Y ∧ debit _ Y < B ∧ dist X Y < ε) :
    A.Rational X ∧ debit _ X ≤ B := by
  let b : EReal := ((A.deg - B : ℝ) : EReal)
  have closed : IsClosed {Y | b ≤ A.d Y} :=
    (Coherent.usc A).isClosed_preimage _
  have le : b ≤ A.d X := by
    refine closed.closure_subset (Metric.mem_closure_iff.mpr ?_)
    intro ε hε
    obtain ⟨Y, r, lt, d⟩ := approx ε hε
    refine ⟨Y, ?_, d⟩
    change b ≤ A.d Y
    rw [← r.coe_rd]
    exact EReal.coe_le_coe_iff.mpr (by unfold debit at lt; linarith)
  obtain ⟨r, rd⟩ := from_floor le
  exact ⟨r, by unfold debit; linarith⟩

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable {W : R.N} {s : Scene t C v} (Z : Gate L) (press : Press C W) (e : ProbeSeed D C)
variable {l : s.ι → (amp t W C).Label G}

lemma Shows.reveal (showing : s.Shows l) :
    ∀ᶠ i in s.F, ∀ r (w : List Bool) (f : Profile G), f ≤ Z.1.profile →
      f.toFun = contour Z.1 v e r →
      dist ((l i).slotK Z.1 Z.2 f) (s.draw Z (printSeed press e.expr w) i) =
        s.δ Z (Scene.tick D W f) (ext (printSeed press e.expr w)) := by
  refine gather SmallIndex.real ?_
  intro r
  refine gather (SmallIndex.countable _) ?_
  intro w
  by_cases h : ∃ f : Profile G, f ≤ Z.1.profile ∧ f.toFun = contour Z.1 v e r
  · obtain ⟨f, hf, eq⟩ := h
    filter_upwards [(showing.tick Z hf).dist_eq (s.seed Z (printSeed press e.expr w))]
      with i hi g _ hg
    rwa [Profile.coe_injective (hg.trans eq.symm)]
  · exact .of_forall fun i f hf eq => (h ⟨f, hf, eq⟩).elim

variable [GermAPI] [SlopeTensor R] [TangentAPI] [R.Coherent]

include press in
lemma Shows.take (showing : s.Shows l)
    {p} (hp : p ∈ t.uses) (I : Box L)
    (hx : (R.ofN C).Rational e.X) (hy : (R.ofN C).Rational e.Y)
    {a b B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hB : startup t (rich p I) e < (b - a) * B) :
    ∀ᶠ i in s.F, ∃ r ∈ Ioo a b,
      ∀ f : Profile G, f ≤ I.profile → f.toFun = contour I v e r →
        let w := (rich p I).2
        ((amp t W C).S I w).Rational ((l i).slotK I w f) ∧
        debit _ ((l i).slotK I w f) ≤ B := by
  let Z := rich p I
  filter_upwards [s.seed_price hp I e hx hy, s.print_bill Z press e.expr,
    showing.reveal Z press e] with i hstart hbill reveal
  obtain ⟨paid, c, toss⟩ := hbill hstart.1
  let cost (w) := s.owes Z (printSeed press e.expr w) i
  have hn (w) : 0 ≤ cost w := s.rich_out showing.rank hp (I := I) (paid w)
  have low : cost [] < (b - a) * B := c.trans_lt (hstart.2.trans_lt hB)
  obtain ⟨r, hr, good⟩ := s.low Z press e cost hn toss ha hab hb low
  refine ⟨r, hr, ?_⟩
  intro f fit eq
  refine closed_ballot _ _ ?_
  intro ε hε
  obtain ⟨w, cw, dw⟩ := good f eq ε hε
  exact ⟨_, paid w, cw, (reveal r w f fit eq).trans_lt dw⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
