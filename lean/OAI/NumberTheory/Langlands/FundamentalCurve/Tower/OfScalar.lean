module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSplit
public import OAI.NumberTheory.Langlands.WireSys.RightAct.ActDeck
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.Base.Coherent

/-! Ingredients for cocycle classification -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open MeasureTheory.Langlands

open scoped Ac
open ArithmeticIntersections WireSys

variable {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] [TowerAPI]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]

abbrev ofScalar : B.D.sub.sys.Emb T.D.sub.sys := Sub.inclusion T.quotient_scalar.sub_le

theorem range_ofScalar : T.ofScalar.range = T.D.fiber.action.fix Set.univ := by
  let a := T.D.fiber
  have eq : a.fix Set.univ = B.D.sub := T.quotient_scalar.fix_fiber
  ext X p
  constructor
  · rintro ⟨q, rfl⟩
    have : (a.fix Set.univ).mem (B.D.sub.incl q) := by
      rw [eq]; exact B.D.sub.incl_mem q
    obtain ⟨u, hu, e⟩ := this
    have h : u = T.ofScalar q := a.sub.incl.injective e
    exact h ▸ hu
  · intro hp
    have : (a.fix Set.univ).mem (a.sub.incl p) := ⟨p, hp, rfl⟩
    rw [eq] at this
    exact ⟨⟨_, this⟩, rfl⟩

theorem fiber_continuous : T.D.fiber.action.IsContinuous :=
  T.complete.continuous.comp _ (continuous_const.prodMk continuous_id)


theorem splits_ofScalar [SplitLevelAPI] {X} {p : B.D.sub.sys.Label (X ⊗ₒ X) G}
    (hp : B.D.sub.sys.IsCocycle X p) :
    T.D.sub.sys.CanSplit X (T.ofScalar.label p) := by
  have := polishSpace_of_lc G
  have := T.complete.complete
  have : B.D.sub.sys.Complete := B.scalar_isLevel.cover.complete
  obtain ⟨u, hu, hm⟩ := T.split (hp.emb B.D.sub.incl) (Sub.hasLabel_incl p)
  obtain ⟨v, rfl⟩ := hm.exists_lift
  have h : T.D.sub.incl.label (T.ofScalar.label p) = B.D.sub.incl.label p := Meter.ext fun _ _ => rfl
  rw [← h] at hu
  exact ⟨v, T.D.sub.incl.label_splits.mp hu⟩

theorem realizes_deck [PolishSpace G] (f : T.K →ₜ* G) :
    ∃ (X : B.R.N) (u : T.D.sub.sys.Label X G),
      0 < T.D.sub.sys.mass X ∧ T.D.fiber.action.HasDeck u f := by
  let q := LieQuotient.ofHom f
  let g := LieQuotient.ofHomIncl f
  have hv := T.complete.quotient q
  obtain ⟨X, m, _, hm⟩ := (Valid.level (T := T) q).cover.regular
  obtain ⟨u, hu⟩ := ((hm.hasLabel.map g g.continuous.measurable).mono hv.sub_le).exists_lift
  refine ⟨X, u, hm.pos, fun k => ?_⟩
  let hq := hv.fiber (.map _)
  refine Meter.ext fun E he => ?_
  rw [Emb.cell_label, Meter.shift, Meter.cell_map _ he]
  apply T.D.fiber.sub.incl.injective
  erw [← SubRightAct.eval_incl, ← Emb.cell_label, ← Emb.cell_label, hu]
  erw [Meter.cell_map _ he, Meter.cell_map _ (he.preimage (measurable_mul_const _)),
    hq.eval k (hm.hasLabel _), hm.eval_cell]
  congr 1
  ext
  change g (_ * (q.proj k)⁻¹) ∈ E ↔ g _ * (f k)⁻¹ ∈ E
  rw [map_mul, map_inv]
  simp [q, g]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
