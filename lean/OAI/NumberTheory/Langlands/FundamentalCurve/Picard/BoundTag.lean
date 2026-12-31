module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Rides
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplitAPI.LevelSplit
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Wreath
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.WireSys.OrbitTag

/-!
# Boxing solutions of relative edges over the discrete Lie level
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open MeasureTheory.Langlands
open WireSys ArithmeticIntersections Filter
open scoped Ac

attribute [local instance 90] polishSpace_of_lc

section

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
  [S.Complete] [S.Independent]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

private lemma has_of_same_edge {u v : S.Label X G}
    (pos : 0 < S.mass X) (eq : u.edge = v.edge)
    {J : S.Sub} (h : J.HasLabel u) : J.HasLabel v := by
  have h₁ : S.Splits X u.edge u := rfl
  have h₂ : S.Splits X u.edge v := eq
  obtain ⟨g, rfl⟩ := h₁.exists_shift h₂ pos
  exact h.shift _

variable {A : Type} [Group A] [TopologicalSpace A] [DiscreteTopology A]
  [Finite A] [MeasurableSpace A] [BorelSpace A]

private lemma induce (d : S.SubRightAct A) [d.sub.sys.Complete]
    (D : S.Sub) (fix : d.fix Set.univ ≤ D) (closed : D.MetricClosed)
    {U : C} (mass : S.mass U = 1) (m : S.Label U A)
    (hr : d.RegularLabel m)
    (massX : S.mass X = 1)
    (split : ∀ q : d.sub.sys.Label (X ⊗ₒ X) G,
      d.sub.sys.IsCocycle X q → S.CanSplit X (d.sub.incl.label q))
    (v : S.Label X G) (hv : d.sub.HasLabel v.edge) :
    ∃ W, S.mass W = 1 ∧ ∃ r : S.Label W (Shuttle A G),
      D.HasLabel r.edge ∧
      ∀ J : S.Sub, J.AttainClosed → J.HasLabel r → J.HasLabel v := by
  let f := d.sub.incl
  have pos : 0 < S.mass X := by rw [massX]; simp
  obtain ⟨m₀, rfl⟩ := hr.hasLabel.exists_lift
  have cov := (SubRightAct.regularLabel_iff m₀).mp hr
  have tag (a g : A) : d.action.act g (m₀.cell {a}) = m₀.cell {a*g} := by
    rw [cov.cell]
    congr 1; ext; simp
  obtain ⟨q, e⟩ := hv.exists_lift
  have co : d.sub.sys.IsCocycle X q := f.label_isCocycle.mp
    (by rw [show f.label q = _ from e]; exact v.isCocycle_edge pos)
  choose y hy using fun g => split _ (co.emb (d.action.act g))
  have eq (g : A) : (y g).edge = f.label ((d.action.act g).label q) := (hy g).symm
  obtain ⟨W, mW, r, p, recover⟩ :=
    wreath f d.action massX mass m₀ tag y q
      (fun g s => by rw [eq]; rfl)
      D closed (fun z hz => fix ⟨z, (fun g _ => hz g), rfl⟩)
  have one : (y 1).edge = v.edge := by
    rw [eq, ← e]
    ext; simp [f]
  exact ⟨W, mW, r, p, fun J hJ jr => has_of_same_edge pos one (recover J hJ jr)⟩

end

variable {B : Base} [B.Valid] [B.R.Ambient]
  (T : Tower B) [T.Valid] [SplitLevelAPI] [TransitionAPI]

private lemma box_scalar {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {X : B.R.N} (pos : 0 < B.R.wires.mass X)
    (r : B.R.wires.Label X G) (hs : B.D.sub.HasLabel r.edge) :
    ∀ᶠ q in atTop, (T.motion q).D.sub.HasLabel r := by
  obtain ⟨q, u, h, hu⟩ := T.split_lie (r.isCocycle_edge pos) hs
  have eq : u.edge = r.edge := h.symm
  filter_upwards [eventually_ge_atTop q] with p hp
  have le := ((T.transition hp).quotient (T.isLevel p) (T.isLevel q)).sub_le
  exact has_of_same_edge pos eq (fun s => le (hu s))

variable [ArtinLevelAPI] [ScalarLevelAPI] [LevelCoverAPI]
    [LevelSplitAPI] [LevelAttainmentAPI]

theorem boundTag (F : GField) : BoundTag T F := by
  have atq q : (T.motion q).D.sub.AttainClosed := by
    have := (T.isLevel q).attained
    exact Sub.attainClosed_of_attained _
  let d := (B.artin F).D.fiber
  have lev := ArtinLevelAPI.level B F
  have c := lev.cover
  have := lev.attained
  refine ⟨Sub.attainClosed_of_attained _, atq, ?_⟩
  have : d.sub.sys.Complete := c.complete
  have : B.D.sub.sys.Complete := B.scalar_isLevel.cover.complete
  obtain ⟨U, m, mass, hr⟩ := c.regular
  intro G _ _ _ _ _ X massX v hv
  have spl (q : d.sub.sys.Label (X ⊗ₒ X) G) :
      d.sub.sys.IsCocycle X q → B.R.wires.CanSplit X (d.sub.incl.label q) :=
    LevelSplitAPI.splits B (B.artin F) lev
  obtain ⟨W, mW, r, e, back⟩ := induce d _ c.fix.le B.D.sub.metricClosed_of_complete
    mass m hr massX spl v hv
  filter_upwards [box_scalar T (mW.symm ▸ one_pos) r e] with p hp
  exact back _ (atq _) hp

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
