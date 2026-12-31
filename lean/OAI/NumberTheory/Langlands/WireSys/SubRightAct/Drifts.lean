module

public import OAI.NumberTheory.Langlands.WireSys.Describes
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.LiftsCoherence
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.EquivScale

/-!
# Translations, independently of resolution choice

There are tensor lifts scaling degree by the prescribed character.
These constitute a coherent right action via the unique based
comparisons; also handle comparisons along inclusions.
-/

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

public section
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]
  (D : R.wires.SubRightAct (TimeGroup G))

/-- Proposed family of tensor lifts on a model. -/
structure Drifts (H : D.sub.sys.ArithModel)
    (r : TimeGroup G → BasedTMap H.F H.F) : Prop where
  lifts (z) : H.Lifts H (D.action.act z) (r z)
  affine (z) : (r z).Affine z.scale 0

variable {D} {c : Bool} {H : D.sub.sys.ArithModel}
  {r : TimeGroup G → BasedTMap H.F H.F}

theorem TranslateLaw.drifts (h : D.TranslateLaw c) :
    D.Drifts (D.sub.horiz c).toArithModel (D.translate c) :=
  ⟨h.lifts, h.affine⟩

theorem ScalesDegree.exists_drifts [BasedLiftAPI c] (h : D.ScalesDegree)
    (v : D.sub.Describes c H) : ∃ r, D.Drifts H r := by
  have l (z : TimeGroup G) :=
    v.full.exists_lift v.generates H v.complete (D.action.act z) (a := z.scale) (by
      intro X p _
      rw [v.d_eq, v.d_eq]
      have e := h z (D.sub.incl_mem p)
      rw [D.eval_incl] at e
      exact e)
  choose r a b using l
  exact ⟨r, a, b⟩

namespace Drifts

variable (h : D.Drifts H r)
include h

theorem scaled (z) : H.ScaledLift H (D.action.act z) (r z) :=
  ⟨h.lifts z, z.scale, z.scale_pos, h.affine z⟩

theorem deg (z) (X : H.R.C) : H.R.deg ((r z).c X) = z.scale * H.R.deg X := by
  rw [h.affine z, zero_mul, add_zero]

theorem rank [BasedTestAPI] (v : D.sub.Describes c H) (z) (X : H.R.G) :
    H.R.rank ((r z).g X) = H.R.rank X := by
  have a : (r z).ScalesRank 1 := by
    refine BasedTestAPI.scales_rank _ v.generates.generic ?_
    intro W p
    obtain ⟨q, rfl⟩ := v.full p
    rw [one_mul, h.lifts]
    exact (H.emb.rk_app _).trans (((D.action.act z).rk_app _).trans (H.emb.rk_app q).symm)
  exact (a X).trans (one_mul _)

variable [BasedUniqueAPI]

theorem one (v : D.sub.Describes c H) :
    Nonempty ((r 1).Iso (.id H.F)) :=
  v.iso (h.scaled _) (D.action.act_one.symm ▸ H.scaledLift_id)

theorem mul (v : D.sub.Describes c H) (z t) :
    Nonempty (((r z).seq (r t)).Iso (r (z*t))) :=
  v.iso ((h.scaled z).seq (h.scaled t)) (D.action.act_mul z t ▸ h.scaled (z*t))

/-- Any composites over an inverse pair are based isomorphic to the identity. -/
theorem inverse (v : D.sub.Describes c H) {z t} (ht : z * t = 1) :
    Nonempty (((r z).seq (r t)).Iso (.id H.F)) := by
  refine v.iso ((h.scaled z).seq (h.scaled t)) ?_
  rw [← D.action.act_mul, ht, D.action.act_one]
  exact H.scaledLift_id

theorem d (v : D.sub.Describes c H) (z) (A : H.R.Bundle) (p : A.Cut) :
    ((r z).bundle A).d ((r z).g.sub p) = z.scale * A.d p := by
  obtain ⟨a⟩ := h.inverse v (mul_inv_cancel z)
  obtain ⟨b⟩ := h.inverse v (inv_mul_cancel z)
  refine (r z).equiv_d ?_ ?_ z.scale_pos (h.affine z) A p
  · exact AF.IsEquiv.of_inverse (G := (r z⁻¹).c) a.c.toAI.symm b.c.toAI
  · exact AF.IsEquiv.of_inverse (G := (r z⁻¹).g) a.g.toAI.symm b.g.toAI

end Drifts

end
end OAI.NumberTheory.Langlands.WireSys.SubRightAct
