module

public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.TimeGroup.Skew
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient

/-! Quotient actions and the compact fiber; compatibility of scalar projection. -/

public section

namespace OAI.NumberTheory.Langlands

open TimeGroup

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {f : TimeGroup G →ₜ* TimeGroup H}

namespace TimeGroup

theorem scalar_surjective : Function.Surjective (scalar (G := G)) :=
  fun z => ⟨(z.1, 1), Prod.ext rfl (Subsingleton.elim ..)⟩

theorem TimePreserving.scalar_comp (hf : TimePreserving f) :
    scalar.comp f = scalar :=
  DFunLike.ext _ _ fun z => Prod.ext (hf.fst z) (Subsingleton.elim ..)

end TimeGroup

namespace WireSys.SubRightAct

variable {C : Ac} [Tensor C] {S : WireSys C}
    {D : S.SubRightAct (TimeGroup G)} {D' : S.SubRightAct (TimeGroup H)}

theorem fix_compactKer (D : S.SubRightAct (TimeGroup G)) (hf : TimePreserving f) :
    D.fiber.fix (compactKer f) = D.fix f.toMonoidHom.ker := by
  rw [fiber, fix_comp]
  apply congrArg
  ext ⟨t,g⟩
  constructor
  · rintro ⟨g, hg, e⟩
    rw [← e]
    exact (hf.apply_eq_one _).mpr ⟨rfl, hg⟩
  · intro h
    obtain ⟨ht : t = 1, hg⟩ := (hf.apply_eq_one (t,g)).mp h
    subst t
    exact ⟨_, hg, rfl⟩

theorem QuotientAction.fiber (q : D.QuotientAction D' f.toMonoidHom)
    (hf : TimePreserving f) :
    D.fiber.QuotientAction D'.fiber (compactPart f).toMonoidHom where
  surjective := hf.compactPart_surjective q.surjective
  comp_le := by
    refine ⟨q.sub_le, fun z X p hp => ?_⟩
    change D'.eval (1, compactPart f z) p = D.eval (1, z) p
    rw [← hf.compact]
    exact (q.eval (1, z) hp).symm
  fix_ker := (fix_compactKer _ hf).trans q.fix_ker

theorem fix_fiber (D : S.SubRightAct (TimeGroup G)) :
    D.fiber.fix Set.univ = D.fix (scalar (G := G)).toMonoidHom.ker := by
  have h : (compactKer (scalar (G := G)) : Set G) = Set.univ :=
    Set.eq_univ_of_forall fun g =>
      show compactPart (scalar (G := G)) g = 1 from Subsingleton.elim ..
  rw [← h]
  exact fix_compactKer D (show TimePreserving (scalar (G := G)) from ⟨fun _ => rfl⟩)

theorem QuotientAction.fix_fiber {D₀ : S.SubRightAct (TimeGroup Unit)}
    (h : D.QuotientAction D₀ scalar.toMonoidHom) :
    D.fiber.fix Set.univ = D₀.sub :=
  (D.fix_fiber).trans h.fix_ker

theorem QuotientAction.scalar_iff (q : D.QuotientAction D' f.toMonoidHom)
    (hf : TimePreserving f)
    (D₀ : S.SubRightAct (TimeGroup Unit)) :
    D.QuotientAction D₀ scalar.toMonoidHom ↔ D'.QuotientAction D₀ scalar.toMonoidHom := by
  nth_rw 1 [← hf.scalar_comp]
  exact ⟨q.cancel, q.trans⟩

end WireSys.SubRightAct

theorem FundamentalCurve.IsCover.quotient_scalar {B : Base} [B.R.NeutralTensor]
    [MeasurableSpace G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} (h : IsCover B D) :
    D.QuotientAction B.D scalar.toMonoidHom :=
  ⟨scalar_surjective, h.extends_scalar, (D.fix_fiber).symm.trans h.fix⟩

end OAI.NumberTheory.Langlands
