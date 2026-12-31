module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.Sector
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.ZeroPath
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Blank.FlatSample

/-! At probe zero every cut is regular and free. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code
open scoped Ac Space

set_option autoImplicit false

variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X : C}

open Filter

namespace Mosaic
variable [LengthComplete C]
variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable [PhaseLaws] [TorsionLaws] [Random.API]
variable {L : Type} [AddCommGroup L] (a : Mosaic L X)


lemma degree_zero (A : Sb X) : a.degree 0 A = 0 := by
  apply le_antisymm
  · simpa using a.upper 0 0 A (by simp [q,Tile.q,Badge.q,deg])
  refine ge_of_tendsto ((a.full 0).lim A) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  let S := Blank.sheet A.obj d 0
  have h : S.routes ((a.ribbon 0).cloud d 0 (fun _ => A)) id (fun _ => A.incl) := by
    refine Ribbon.routes_cloud ?_ (fun _ _ _ => ?_)
    · intro f hf
      obtain ⟨_,_,_,_,hg,e⟩ := Blank.expand hf
      simp only [id_eq,e,Mor.map_sum,Space.map_smul]
      exact Tape.sum_values (fun i _ => a.zero_scalar (hg i) _)
    · exact A.incl_mem _
  rw [EReal.coe_nonneg, sub_nonneg, Sb.rk_eq,Length.sb, ← Blank.mass A.obj hd 0]
  exact h.mass_le (fun _ _ hz => funext fun s =>
    A.incl_monic ((hz s).trans (Mor.map_zero _).symm))


end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
