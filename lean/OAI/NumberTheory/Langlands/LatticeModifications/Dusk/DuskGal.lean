module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Identifying the Artin level

Unary cuts at the gal lock are exactly the subsystem for the splitter Artin level,
and action corresponds along projection. Also via the Lie stage for the Artin quotient.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk
open ArithmeticIntersections Arith FundamentalCurve WireSys

section
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {G : Type} [Group G] [TopologicalSpace G]

structure Matches (L : T.Lock) (D : B.R.wires.SubRightAct (TimeGroup G))
    (f : T.K →ₜ* G) : Prop where
  range : L.ambient.range = D.sub
  act (z : T.Z) {X} (x : L.unary.pred X) :
    L.ambient (L.shift z x) = D.eval (TimeGroup.map f z) (L.ambient x)

lemma matches_of_quotient (L : T.Lock) (D : B.R.wires.SubRightAct (TimeGroup G))
    (f : T.K →ₜ* G) (h : T.D.QuotientAction D (TimeGroup.map f).toMonoidHom)
    (e : f.toMonoidHom.ker = L.H) : Matches L D f := by
  have s : L.ambient.range = D.sub := by
    rw [Tower.Lock.ambient, Emb.range_comp, Emb.range_incl]
    change T.D.fiber.fix L.H = D.sub
    rw [← e]
    exact (h.fiber (.map f)).fix_ker
  refine ⟨s, fun z _ x => ?_⟩
  have m := L.ambient.app_mem_range x
  rw [s] at m
  exact (T.D.eval_incl z (L.unarySub.incl x)).symm.trans (h.eval z m)

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (T : Tower W.B)

structure GalLevel : Prop where
  artin : Matches (gal W T) (W.B.artin S.split).D (GalCompact.artin T.K S.split)
  lie : Matches (gal W T) (T.motion (LieQuotient.artin T.K S.split)).D
    (LieQuotient.artin T.K S.split).proj

theorem galLevel_aux [W.B.Valid] [T.Valid] [TowerAPI] [ArtinLevelAPI] :
    GalLevel W T := by
  constructor
  · exact matches_of_quotient _ _ _
      ((T.proj_artin _).quotient (ArtinLevelAPI.level ..)) (ker_eq W T)
  · refine matches_of_quotient _ _ _ (T.complete.quotient _) ?_
    rw [LieQuotient.ker_proj, LieQuotient.kernel_artin]
    exact ker_eq W T

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
