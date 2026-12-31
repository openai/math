module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Recovers
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveRegular
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.ActiveTest
import OAI.NumberTheory.Langlands.WireSys.ArithModel.ModelPairAttain
import OAI.NumberTheory.Langlands.WireSys.MetricClosure

/-!
# Full recovery from clear constants by section detection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y) (A : T.Atlas) [A.Valid] {w : ℝ}

/-- Recovery test from all sections, finite-degree horizontal case. -/
def Detects : Prop :=
  ∀ {X} (p : (e.F.bundle X).Cut), e.tower.sample.Core (e.F.bundle X) p →
    (e.F.bundle X).d p ≠ ⊥ →
    (∀ w (hw : 0 ≤ w), ∃ q, e.model.pair X (A.wire hw) q =
      (e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) p) →
    ∃ q, e.cut q = p

variable {e A} [T.product.Valid]
  [SecondCountableTopology T.K] [KernelAPI] [e.R.Ambient] [e.Front A]
  [OptimizationAPI] [FiniteTestAPI] [e.Valid]

theorem Detects.recovers (h : e.Detects A) : e.Recovers := by
  intro S E inv att cap X x
  refine closure_minimal ?_ (E.extend.metricClosed_range X) ((E.regular A).dense X x)
  intro p hp
  have k := E.core p
  suffices ∃ q, e.cut q = E.model.cut p from by
    obtain ⟨q,hq⟩ := this
    exact ⟨q,E.model.cut_injective ((E.extends_cut _).trans hq)⟩
  refine h _ k hp ?_
  intro w hw
  obtain ⟨q,hq⟩ := E.exists_section A hw p
  have hc : E.model.d q = 0 := by
    rw [← E.model.d_pair, hq]
    exact (e.front_good A).sectionLaws.clear_sections hw k
  obtain ⟨r,rfl⟩ := cap.out q hc
  refine ⟨r, ?_⟩
  rw [← hq, e.model.pair_pull, E.model.pair_pull, E.extends_cut]
  rfl

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
