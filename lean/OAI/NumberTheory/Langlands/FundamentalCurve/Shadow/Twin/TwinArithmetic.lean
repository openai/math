module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin.TwinCriterion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Clear splitting gives algebraically closed arithmetic scalars
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
open scoped Ac
open ArithmeticIntersections Arith

variable (R : Arith) [R.NeutralTensor]

private theorem range {X Y : R.N} (f : Mor X Y) :
    R.wires.map f ⊤ = (R.nGen.map f).range := by
  exact Mor.push_top _

variable [ClearSplitAPI]

private theorem split (h : R.DescentScope) : Split R.wires where
  pos X n := by
    refine (R.wires.mass_nonneg X).lt_of_ne ?_
    intro e
    apply n
    apply len_faithful
    change 0 = (WireSys.ofCategory R.G).mass (R.nGen X) at e
    rw [WireSys.mass_ofCategory] at e
    exact e.symm
  faith f z := by
    rw [range] at z
    apply R.faithful_nGen
    rw [AF.map_zero]
    apply (len_faithful R.G).rk_eq_zero.mp
    rw [Length.rk,z,Length.sb_bot]
  split p coc cells := by
    have clear s : R.wireDeg (p.cell s) = 0 := by
      obtain ⟨f,e⟩ := cells s
      rw [← e,range,← R.exact_nGen.sub_range]
      exact R.clear_sub_nGen _
    obtain ⟨u,w,v⟩ := ClearSplitAPI.splits h coc clear
    refine ⟨u,w,fun s => ?_⟩
    obtain ⟨a,e⟩ := (R.exists_sub_nGen_iff _ _).mpr (v s)
    exact ⟨_,a.incl, (range R _).trans e⟩

public theorem closed [MeterBridge] [R.Coherent] (h : R.DescentScope) : IsAlgClosed R.k :=
  criterion R.wires (split R h) R.kEnd

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
