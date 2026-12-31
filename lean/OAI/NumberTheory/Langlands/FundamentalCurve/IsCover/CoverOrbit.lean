module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.HasOrbitExt.OrbitExt
public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Match
import OAI.NumberTheory.Langlands.Faithful

/-!
# Comparing actions given orbit extension

An inclusion of covers induces a skew map by the orbit extension property.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.IsCover

open WireSys SubRightAct TimeGroup

variable {B : Base} [B.R.NeutralTensor]
  {G H : Type} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [MeasurableSpace G] [MeasurableSpace H]
  {a : B.R.wires.SubRightAct (TimeGroup G)}
  {b : B.R.wires.SubRightAct (TimeGroup H)}

theorem skew_of_orbit [CompactSpace H] [MeasurableEq H] [MeasurableMul H]
    (ha : IsCover B a) (hb : IsCover B b) (hle : b.sub ≤ a.sub)
    (ho : b.fiber.action.HasOrbitExt B.R.wires) :
    ∃ f : TimeGroup G →ₜ* TimeGroup H, TimePreserving f ∧ b.comp f.toMonoidHom ≤ a := by
  apply exists_skew ha.continuous hb.continuous hb.faithful hle
  intro z
  let w : TimeGroup H := (z.1, 1)
  let e := (a.sub.incl.comp (a.action.act z)).comp (Sub.inclusion hle)
  let f := b.sub.incl.comp (b.action.act w)
  have e_apply {X} (p : b.sub.sys.pred X) : e p = a.eval z (b.sub.incl p) :=
    (a.eval_incl z (Sub.inclusion hle p)).symm
  have f_apply {X} (p : b.sub.sys.pred X) : f p = b.eval w (b.sub.incl p) :=
    (b.eval_incl w p).symm
  have he : b.fiber.action.fix Set.univ ≤ e.eqLocus f := by
    intro X p hp
    have hp' : B.D.sub.mem (b.sub.incl p) := by
      rw [← hb.fix]
      exact ⟨p,hp,rfl⟩
    show e p = f p
    rw [e_apply, f_apply]
    exact (ha.extends_scalar.2 z hp').symm.trans (hb.extends_scalar.2 w hp')
  obtain ⟨g,hg⟩ := ho e f he
  refine ⟨g, ?_⟩
  intro X p hp
  have hmul : (z.1, g) = ((1,g) : TimeGroup H) * w :=
    Prod.ext (one_mul _).symm (mul_one _).symm
  erw [hmul, b.eval_of_mem _ hp, RightAct.act_mul_app]
  change f.comp (b.fiber.action.act g) ⟨p,hp⟩ = _
  rw [hg]
  exact e_apply _

end OAI.NumberTheory.Langlands.FundamentalCurve.IsCover
