module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shuffle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# Independent motions and permutations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open Topology

variable (T)

/-- Independent motions and shuffles on the completed product. -/
def dance (J : Type) [Finite J] : (T.prod J).RightAct (Shuffle T.Z J) where
  act z := (T.reindex z.perm.toEmbedding).comp (T.act z.move)
  act_one := by
    change (T.reindex (.refl J)).comp (T.act 1) = _
    rw [reindex_refl, act_one, Emb.id_comp]
  act_mul z w := Emb.ext fun p => by
    simp only [Emb.comp_app, act_reindex]
    rw [← act_mul]
    rw [show (z*w).perm.toEmbedding =
      z.perm.toEmbedding.trans w.perm.toEmbedding from rfl, reindex_trans]
    rfl

variable [T.ProductLaws]

theorem continuous_dance : (T.dance J).IsContinuous := by
  intro X p
  refine continuous_iff_continuousAt.mpr fun z => ?_
  obtain ⟨h,e⟩ := Shuffle.tendsto_iff.mp (continuous_id'.tendsto z)
  have iso := isometry_iff_dist_eq.mpr ((T.reindex z.perm.toEmbedding).dist_app (X := X))
  refine ((iso.continuous.tendsto _).comp (((T.continuous_act p).tendsto _).comp h)).congr' ?_
  filter_upwards [e] with w hw
  change _ = T.reindex w.perm.toEmbedding _
  rw [hw]; rfl

theorem dance_axis (z : Shuffle T.Z J) (j : J) (p : T.unary.pred X) :
    (T.dance J).act z (T.axis j p) = T.axis (z.perm j) (T.D.action.act (z.move j) p) := by
  change T.reindex z.perm.toEmbedding (T.act z.move (T.axis j p)) = _
  rw [act_axis, reindex_axis]
  rfl

theorem faithful_dance (h : Function.Injective T.D.action.act) :
    Function.Injective (T.dance J).act := by
  intro z w e
  have eq (j) {X} (p : T.unary.pred X) :
      T.axis (z.perm j) (T.D.action.act (z.move j) p) =
        T.axis (w.perm j) (T.D.action.act (w.move j) p) := by
    rw [← dance_axis, ← dance_axis, e]
  have perm : z.perm = w.perm := by
    refine Equiv.ext fun j => ?_
    by_contra ne
    obtain ⟨g,hg⟩ := exists_ne (1 : T.Z)
    apply hg
    apply h
    refine Emb.ext fun p => (T.axis (z.perm j)).injective ?_
    rw [RightAct.act_one_app, ← actAt_axis]
    apply (T.mem_const.mp _) g
    have ep := eq j (T.D.action.act (z.move j)⁻¹ p)
    rw [RightAct.act_act_inv] at ep
    rw [ep]
    exact T.axis_const ne _
  rw [perm] at eq
  exact Shuffle.ext (funext fun j => h (Emb.ext fun p => (T.axis _).injective (eq j p))) perm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
