module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.FixedSlice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.GalCompatible
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseTails
public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Match
import OAI.NumberTheory.Langlands.WireSys.RegularOrbitExt
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Action beyond the split branch

Skew the time-preserving action on the split sample, starting with
a regular witness label. The sole missing input for this is boxing a
relative edge: lifting it to some Lie level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open CategoryTheory.Langlands
open Filter ArithmeticIntersections TimeGroup WireSys SubRightAct

variable {B : Base} [B.Valid] [B.R.Ambient]
  (T : Tower B) [T.Valid]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

/-- Action of a split sample packed at some Lie level and admitting
skew action of the corresponding time subgroup in the tower. -/
structure Rides (F : GField) (s : Sample B.P G)
    (b : ZF T.K F.base →ₜ* TimeGroup G) : Prop where
  time : TimePreserving b
  level : ∃ q, s.D.sub ≤ (T.motion q).D.sub
  rides (z : ZF T.K F.base) {X : B.R.N} {x : B.R.wires.pred X} :
    s.D.sub.mem x → s.D.eval (b z) x = T.D.eval (ZF.subtype T.K F.base z) x

/-- Input obtained using scalar splitting of induced edges. -/
structure BoundTag (F : GField) : Prop where
  artin : (B.artin F).D.sub.AttainClosed
  attain (q : LieQuotient T.K) : (T.motion q).D.sub.AttainClosed
  box {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {X : B.R.N} (hX : B.R.wires.mass X = 1)
    (r : B.R.wires.Label X G) : (B.artin F).D.sub.HasLabel r.edge →
    ∀ᶠ q in atTop, (T.motion q).D.sub.HasLabel r

variable {T} {s : Sample B.P G} {F : GField}

namespace BoundTag

variable [ArtinLevelAPI] [TransitionAPI]

private lemma artin_sub (T : Tower B) [T.Valid] (F : GField) :
    ∀ᶠ q in atTop, (B.artin F).D.sub ≤ (T.motion q).D.sub := by
  filter_upwards [(T.proj_artin F).factor_eventually] with q h
  obtain ⟨_, tr, -⟩ := h
  exact (tr.quotient (T.isLevel q) (ArtinLevelAPI.level B F)).sub_le

private lemma pack
    (h : BoundTag T F) (hs : s.Action)
    (fix : s.D.fiber.fix Set.univ = (B.artin F).D.sub)
    {X : B.R.N} (hX : B.R.wires.mass X = 1)
    {r : B.R.wires.Label X G} (hr : s.D.fiber.RegularLabel r) :
    ∃ q, s.D.sub ≤ (T.motion q).D.sub := by
  have : s.D.fiber.sub.sys.Complete := hs.D_complete
  have c : s.D.fiber.IsContinuous := hs.D_continuous.comp _ (continuous_const.prodMk continuous_id)
  obtain ⟨q, p, u⟩ := ((h.box hX r (fix ▸ hr.edge_fixed)).and (artin_sub T F)).exists
  exact ⟨q, hr.generate c p (h.attain _) (fix.trans_le u)⟩

end BoundTag

omit [B.Valid] [MeasurableSpace G] [BorelSpace G] in
private lemma skew
    {K : Type} [Group K] [TopologicalSpace K]
    {a : B.R.wires.SubRightAct (TimeGroup K)}
    {d : B.R.wires.SubRightAct (TimeGroup G)}
    (ca : a.IsContinuous) (cd : d.IsContinuous)
    (inj : Function.Injective d.fiber.action.act)
    (orbit : d.fiber.action.HasOrbitExt B.R.wires)
    (le : d.sub ≤ a.sub)
    (sync : ∀ (z : TimeGroup K) {X} (x : B.R.wires.pred X),
      (d.fiber.fix Set.univ).mem x → a.eval z x = d.eval (z.1, 1) x) :
    ∃ f : TimeGroup K →ₜ* TimeGroup G, TimePreserving f ∧ d.comp f.toMonoidHom ≤ a := by
  -- As in IsCover.skew_of_orbit; compare after first shifting to remove time
  apply exists_skew ca cd inj le
  intro z
  let i := Sub.inclusion le
  let e := (a.sub.incl.comp (a.action.act z)).comp i
  let f := d.sub.incl.comp (d.action.act (z.1, 1))
  have e_apply {X} (p : d.sub.sys.pred X) : e p = a.eval z (d.sub.incl p) :=
    (a.eval_incl z (i p)).symm
  have key : d.fiber.action.fix Set.univ ≤ e.eqLocus f :=
    fun _ p hp => (e_apply p).trans ((sync z _ ⟨p, hp, rfl⟩).trans (d.eval_incl ..))
  obtain ⟨g, hg⟩ := orbit e f key
  refine ⟨g, fun X p hp => ?_⟩
  erw [show (z.1, g) = (1, g) * (z.1, 1) by simp, d.eval_of_mem _ hp,
    RightAct.act_mul_app]
  change f.comp (d.fiber.action.act g) ⟨p, hp⟩ = _
  rw [hg]
  exact e_apply _

private lemma eval_artin [ArtinLevelAPI] [TransitionAPI] [TowerCompletionAPI]
    (z : ZF T.K F.base) {X} (p : B.R.wires.pred X) (hp : (B.artin F).D.sub.mem p) :
    T.D.eval (ZF.subtype T.K F.base z) p = (B.artin F).D.eval (z.1, 1) p := by
  have eq : TimeGroup.map (GalCompact.artin T.K F) (ZF.subtype T.K F.base z) = (z.1, 1) := by
    refine Prod.ext rfl ?_
    exact F.proj_eq_one.mpr ((mem_KF T.K F.base _).mp z.2.property)
  rw [((T.proj_artin F).quotient (ArtinLevelAPI.level B F)).eval _ hp, ← eq]
  rfl

omit [B.Valid] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
private lemma fiber_eq
    (h : FixedSlice (B.artin F).D s.D) :
    s.D.fiber.fix Set.univ = (B.artin F).D.sub := by
  rw [← h.fixed, fiber, fix_comp]
  congr 1
  exact Set.ext fun z => ⟨by rintro ⟨x, _, rfl⟩; rfl,
    fun hz => ⟨z.2, trivial, Prod.ext hz.symm rfl⟩⟩

open Transverse

theorem rides_exists
    [KernelAPI] [OptimizationAPI] [HaveTapeSource]
    [ArtinLevelAPI] [TransitionAPI] [TowerCompletionAPI]
    [WitnessAPI] [BaseStrongAPI] [BaseTailsAPI]
    (h : BoundTag T F) (hs : s.Action)
    (inj : Function.Injective s.D.fiber.action.act)
    (sel : ∀ p e, e ∈ s.sel p ↔
      e ∈ (B.artin F).sample.sel p ∧ (B.artin F).sample.h p e = 1) :
    ∃ b, Rides T F s b := by
  have hfix : FixedSlice (B.artin F).D s.D :=
    fixedSlice_level _ (ArtinLevelAPI.level B F) h.artin hs sel
  have mass : B.R.wires.mass = len B.R.N :=
    funext fun X => mass_ofCategory B.R.G (B.R.nGen X)
  have := (BaseStrongAPI.strong B).universal.hasTransverse B.R.wires mass
  have tails : Tails B.R.wires.mass := mass.symm ▸ BaseTailsAPI.tails B
  have : s.D.fiber.sub.sys.Complete := hs.D_complete
  have c : s.D.fiber.IsContinuous :=
    hs.D_continuous.comp _ (continuous_const.prodMk continuous_id)
  obtain ⟨X, hX, r, _, own, cov⟩ := WitnessAPI.regular_sub tails s.D.fiber c inj
  have hr : s.D.fiber.RegularLabel r := ⟨by rw [hX]; simp, own, cov⟩
  obtain ⟨q, l⟩ := h.pack hs (fiber_eq hfix) hX hr
  have orb : s.D.fiber.action.HasOrbitExt B.R.wires := by
    obtain ⟨m, rfl⟩ := hr.hasLabel.exists_lift
    exact ((regularLabel_iff m).mp hr).hasOrbitExt c
  let a := T.D.comp (ZF.subtype T.K F.base).toMonoidHom
  have sync (z : ZF T.K F.base) {X} (p : B.R.wires.pred X)
      (hp : (s.D.fiber.fix Set.univ).mem p) : a.eval z p = s.D.eval (z.1, 1) p := by
    rw [fiber_eq hfix] at hp
    exact (eval_artin z p hp).trans (hfix.eval (z.1, 1) hp).symm
  obtain ⟨b, tb, m⟩ := skew (a := a)
    (T.complete.continuous.comp _ (ZF.subtype T.K F.base).continuous)
    hs.D_continuous inj orb
    (l.trans (T.complete.quotient q).sub_le) sync
  exact ⟨b, tb, ⟨q, l⟩, fun z _ _ hp => eval_eq_of_le m z hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
