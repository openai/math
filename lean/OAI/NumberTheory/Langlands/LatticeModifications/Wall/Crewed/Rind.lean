module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Integral harvest interface
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

structure Rind (S : Shape R) : Prop where
  split {B : Bunker S} (h : B.Harvest) (i : B.I) (d e : VDiv (B.M i).param)
    (hd : d.Effective) (he : e.Effective) :
    ∃ j, ∃ g ∈ B.moves i j, g.OK ∧
      ∃ c : VDiv (B.M j).param, c.Effective ∧ ∀ y : (B.M j).param.Touch,
        y.val c = min (y.eval (g.fee (RealCoeff.of d))) (y.eval (g.fee (RealCoeff.of e)))
  tiny {B : Bunker S} (h : B.Harvest) (day : ∀ i, (B.M i).Day B.dim)
    (i : B.I) (J) (l : (B.M i).Level J) :
    ∃ j, ∃ g ∈ B.moves i j, ∃ d : VDiv (B.M j).param,
      d.Effective ∧ g.Claims J (RealCoeff.of d) ∧ g.Virtue (RealCoeff.of d)

lemma parts_integral {N : Farm P} {n} (day : N.Day n) {c d e : VDiv N.param}
    (h : ∀ y : N.param.Touch, y.val c = min (y.val d) (y.val e)) :
    ∃ l r : VDiv N.param, l.Effective ∧ r.Effective ∧ d = c+l ∧ e = c+r ∧
      Disjoint (N.supp (RealCoeff.of l)) (N.supp (RealCoeff.of r)) := by
  obtain ⟨D⟩ := day.rows
  have dl : (d-c).Effective := D.detect _ fun _ => by
    rw [map_sub,h]
    exact sub_nonneg.mpr (min_le_left ..)
  have er : (e-c).Effective := D.detect _ fun _ => by
    rw [map_sub,h]
    exact sub_nonneg.mpr (min_le_right ..)
  refine ⟨_,_,dl,er,by abel,by abel,Set.disjoint_left.mpr ?_⟩
  intro x hl hr
  obtain ⟨y, e⟩ := day.center x
  have h₁ := (y.center_mem day.good.toRegular (VDivR.eff_of dl)).mp (e.symm ▸ hl)
  have h₂ := (y.center_mem day.good.toRegular (VDivR.eff_of er)).mp (e.symm ▸ hr)
  rw [y.eval_of,map_sub,sub_pos] at h₁ h₂
  exact (lt_min h₁ h₂).ne (h y)

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
