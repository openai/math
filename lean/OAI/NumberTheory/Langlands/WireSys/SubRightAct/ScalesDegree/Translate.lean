module

public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.ResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueContinuous
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# The chosen lift of a degree-scaling action

Applicability of the based tensor lift, and verifying the scale
factor on all coherent objects via uniqueness of based lift.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {c : Bool} [BasedLiftAPI c]
variable (h : D.ScalesDegree) (v : (D.sub.horiz c).Valid c)
include h v

private theorem lift_exists (z : TimeGroup G) :
    ∃ m, (D.sub.horiz c).Lifts (D.sub.horiz c).toArithModel (D.action.act z) m ∧
      m.Affine z.scale 0 :=
  v.lift v le_rfl (D.action.act z) (by
    intro X p _
    have e := h z (D.sub.incl_mem p)
    rw [D.eval_incl] at e
    exact e)

private theorem scaled (z : TimeGroup G) :
    (D.sub.horiz c).ScaledLift (D.sub.horiz c).toArithModel
      (D.action.act z) (D.translate c z) := by
  obtain ⟨m,hm,ha⟩ := lift_exists h v z
  exact (D.sub.horiz c).liftEnd_spec_of_exists _ ⟨m,hm,z.scale,z.scale_pos,ha⟩

theorem translate_lifts (z : TimeGroup G) :
    (D.sub.horiz c).Lifts (D.sub.horiz c).toArithModel
      (D.action.act z) (D.translate c z) :=
  (scaled h v z).1

theorem translate_affine [BasedUniqueAPI] (z : TimeGroup G) :
    (D.translate c z).Affine z.scale 0 := by
  obtain ⟨m,hm,ha⟩ := lift_exists h v z
  obtain ⟨hn,_,_,hb⟩ := scaled h v z
  obtain ⟨i⟩ := ((D.translate c z).nonempty_iso_iff m v.generates
    (fun _ => hb.continuousForms) (fun _ => ha.continuousForms)).mpr (by
      intro X p
      obtain ⟨q,rfl⟩ := v.full p
      exact (hn q).trans (hm q).symm)
  intro X
  exact ((D.sub.horiz c).R.deg_iso (i.c.app X)).trans (ha X)

theorem translate_deg [BasedUniqueAPI] (z : TimeGroup G) (X : (D.sub.horiz c).R.C) :
    (D.sub.horiz c).R.deg ((D.translate c z).c X) = z.scale * (D.sub.horiz c).R.deg X := by
  rw [h.translate_affine v z X,zero_mul,add_zero]

theorem translate_rank [BasedTestAPI] (z : TimeGroup G) (X : (D.sub.horiz c).R.G) :
    (D.sub.horiz c).R.rank ((D.translate c z).g X) = (D.sub.horiz c).R.rank X := by
  have hs : (D.translate c z).ScalesRank 1 := by
    refine BasedTestAPI.scales_rank _ v.generates.generic ?_
    intro Y p
    obtain ⟨q,rfl⟩ := v.full p
    rw [one_mul,h.translate_lifts v z q]
    exact ((D.sub.horiz c).emb.rk_app _).trans
      (((D.action.act z).rk_app q).trans ((D.sub.horiz c).emb.rk_app q).symm)
  exact (hs X).trans (one_mul _)

theorem translate_rk [BasedTestAPI] (z : TimeGroup G) (X : (D.sub.horiz c).R.C) :
    (D.sub.horiz c).R.rk ((D.translate c z).c X) = (D.sub.horiz c).R.rk X :=
  ((D.sub.horiz c).R.rank_iso ((D.translate c z).fiber.app X)).trans (h.translate_rank v z _)
