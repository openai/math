module
import Mathlib.Topology.Algebra.ClopenNhdofOne
public import OAI.NumberTheory.Langlands.Period.Factor.Transport
public import OAI.NumberTheory.Langlands.Period.MonodromyClosure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
public import OAI.NumberTheory.Langlands.LocalWD.Realization

/-!
# From frame compatibility and monodromy to factor comparison
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Factor

open scoped TensorProduct
open Function Module Filter Topology

open LocalWD

variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p)

variable [PeriodRings] [PeriodRingFacts]
variable (X Y : FRep (QpBar p) (AbsGal K)) (H : OpenSubgroup (AbsGal K))

variable [PeriodMonodromy]

lemma enoughPeriods (hx : X.LocalGeometric) (r : Rigid h) :
    ∃ J : OpenSubgroup (AbsGal K), J ≤ H ∧ J.toSubgroup.Normal ∧
      ∀ H' ≤ J, Expected h X H' := by
  obtain ⟨U,u,a⟩ := (hx.dRAdmissible h).potSt (openEmbedding h).isOpen_range
    (openEmbedding h).continuous
  let V : OpenSubgroup (AbsGal K) := ⟨U,u⟩
  let B := H ⊓ V
  obtain ⟨J,j⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    ⟨B.isClosed,B.isOpen⟩ B.one_mem
  have le : J.toOpenSubgroup ≤ H ⊓ V := j
  refine ⟨J.toOpenSubgroup,(le_inf_iff.mp le).1,inferInstance,?_⟩
  intro H' h'
  have le' : H'.toSubgroup ≤ U := show H' ≤ V from h'.trans (le_inf_iff.mp le).2
  exact (factors h X H' r).expected (FRep.Admissible.comp a (Subgroup.inclusion le'))

lemma of_fontaine [LocalWDData]
    (fon : ∃ r : Rigid h, Nonempty
      ((P.comparison _ r).Compatible (Local.extract K p) FRep.LocalGeometric)) :
    Nonempty (Comparison h) := by
  obtain ⟨r,⟨c⟩⟩ := fon
  let frame (X : FRep (QpBar p) (AbsGal K)) (hx : X.LocalGeometric) : (P.comparison _ r).Frame X X.localWD := c.frame hx
  exact ⟨{
    factor_surjective := surv h
    factors X H := factors h X H r
    enough X hx H := enoughPeriods h X H hx r
    map X hx := transport (frame X hx)
    realizes X hx γ H := realizes H (frame X hx) γ
    natural X Y hx hy _ f x _ := by
      have eq : X.localWDMap f = (frame X hx).map (frame Y hy) f := c.map_eq hx hy f
      rw [eq]
      exact transport_map _ _ _ _
  }⟩

end OAI.NumberTheory.Langlands.Period.Factor

namespace OAI.NumberTheory.Langlands.Period.Factor

open scoped Canonical LocalWD.Canonical

/-- Verification target; see statement. -/
theorem factor_comparison {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p) :
    Nonempty (Comparison h) :=
  of_fontaine h (LocalWD.Canonical.fontaine K p h)
