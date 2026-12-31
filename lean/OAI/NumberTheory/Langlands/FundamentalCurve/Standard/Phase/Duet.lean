module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Reel
public import OAI.NumberTheory.Langlands.Meter.Proj
import OAI.NumberTheory.Langlands.AcProjectors
import OAI.NumberTheory.Langlands.Meter.Extend
import OAI.NumberTheory.Langlands.Meter.Categorical
import OAI.NumberTheory.Langlands.Meter.Joint

/-!
# The duet meter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections Arith
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
variable {R : Arith} {X Y : R.Bundle}

variable {e d : Set G}
variable [Meshes] [SecondCountableTopology G] [R.Coherent]

set_option backward.isDefEq.respectTransparency.types false in
lemma fill (r : Reel G X) :
    ∃ m : Meter X.Cut G, ∀ e, Thin e → m.proj e = r.proj e := by
  let z : NNReal := ⟨_, (len _).nonneg X.gen⟩
  have idem {e} (h : Thin e) : (r.proj e).Idem := r.idem h
  have ran {e} (h : Thin e) : (r.proj e).range = (r.proj eᶜ).ker := by
    rw [r.compl h,(idem h).ker_compl]
  have comm {d e} (h : Thin d) (g : Thin e) :
      r.proj d ≫ₐ r.proj e = r.proj e ≫ₐ r.proj d := by
    rw [r.inter h g,r.inter g h,Set.inter_comm]
  refine Exists.elim (Meter.exists_of_algebra (z • haarProb G) ?_ Thin.generates
    (fun e => (r.proj e).range) (by simp [r.empty]) (by simp [r.univ]) ?_ ?_ ?_) ?_
  · exact ⟨Thin.empty,fun _ => Thin.compl,fun _ _ => Thin.union⟩
  · intro _ _ a b
    rw [← r.inter a b,(idem a).range_seq (idem b) (comm a b)]
  · intro s t a b
    change Thin s at a
    change Thin t at b
    rw [ran (a.union b),ran a,ran b,Set.compl_union, ← r.inter a.compl b.compl,
      (idem a.compl).ker_seq (idem b.compl) (comm a.compl b.compl)]
  · intro e a
    rw [Sb.rk_bot,sub_zero]
    change _ = (len _).rk _
    rw [r.law a,mul_comm]
    simp [measureReal_def,z]
    exact .inl rfl

  · rintro m ⟨-,cell⟩
    exact ⟨m,fun e h => m.proj_eq_of_range h.measurableSet _ (cell e h).ge
      (by rw [cell _ h.compl,r.compl h])⟩

/-- Meter combining two reels. Only this property of it will matter. -/
def Duet (r : Reel G X) (s : Reel G Y) (m : Meter (X.tensor Y).Cut (G × G)) : Prop :=
  ∀ ⦃e d⦄, Thin e → Thin d → m.proj (e ×ˢ d) = r.proj e ⊗ₐ s.proj d

lemma duet_exists (r : Reel G X) (s : Reel G Y) :
    ∃ m, Duet r s m := by
  obtain ⟨m,x⟩ := fill r
  obtain ⟨n,y⟩ := fill s
  refine ⟨m.tensor n (Sb.pair _ _),fun e d h k => ?_⟩
  let := TopologicalSpace.metrizableSpaceMetric G
  have j := (m.commute_onLeft_onRight n (Sb.pair _ _)).joint
  rw [← x _ h,← y _ k]
  exact Meter.proj_tensor j h.measurableSet k.measurableSet
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
