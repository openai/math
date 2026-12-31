module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Insertion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullClear
public import OAI.NumberTheory.Langlands.FundamentalCurve.PersistenceCuts
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.WireSys.RightAct.Family.AxisExtend
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Realization from prescribed axis behavior
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Realization

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [T.product.Valid]
  [LevelSourceAPI] [TowerCompletionAPI] [PersistenceAPI]
  (e : T.Realization J) [e.Valid]

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [PersistenceAPI] in
private theorem horizontal [e.tower.Valid]
    (h : ∀ (j : J) {X} (q : T.unary.pred X), e.tower.D.sub.mem (e.onWire (T.axis j q)))
    (p : (T.prod J).pred X) :
    e.tower.D.sub.mem (e.onWire p) := by
  have : e.tower.unary.Attained := e.tower.complete.attained
  exact T.product.maps_of_axis e.neutralEmb (Sub.attainClosed_of_attained _) h p

theorem allClear
    (h : ∀ (j : J) {X} (q : T.unary.pred X), (e.F.bundle X).Clear (e.cut (T.axis j q))) :
    e.AllClear := by
  have : e.tower.Valid := T.map_valid e.strong e.preserves
  have hh (j : J) {X} (q : T.unary.pred X) :=
    (e.tower.full_clear (e.onWire (T.axis j q))).mp (h j q)
  have hh' := fun {X} => e.horizontal (X := X) (fun j _ q => (hh j q).1)
  refine { toValid := inferInstance, clear := fun p =>
    (e.tower.full_clear (e.onWire p)).mpr ⟨hh' p, fun z => ?_⟩ }
  exact (T.product.eval_of_axis e.neutralEmb e.tower.D hh' (.id _) z
    (fun j _ q => ((hh j q).2 z).symm) p).symm

theorem active_valid
    (h : ∀ (j : J), j ≠ y → ∀ {X} (q : T.unary.pred X), (e.F.bundle X).Clear (e.cut (T.axis j q)))
    (hy : ∀ {X} (q : T.unary.pred X),
      e.onWire (T.axis y q) = e.strong.wireEmb (T.D.sub.incl q)) :
    (e.active y).Valid := by
  have : e.tower.Valid := T.map_valid e.strong e.preserves
  have hh (j : J) (ne : j ≠ y) {X} (q : T.unary.pred X) :=
    (e.tower.full_clear (e.onWire (T.axis j q))).mp (h j ne q)
  have cp := PersistenceAPI.full T e.strong e.preserves
  have hh' {X} (p : (T.prod J).pred X) : e.tower.D.sub.mem (e.onWire p) := by
    refine e.horizontal ?_ p
    intro j _ q
    by_cases ne : j = y
    · rw [ne, hy]
      exact cp.maps q.property
    exact (hh j ne q).1
  refine ⟨hh', ?_, fun q => (hy q).trans (e.strong.wireEmb_app _)⟩
  intro X z p
  refine T.product.eval_of_axis e.neutralEmb e.tower.D hh' (T.actAt y z) z ?_ p
  intro j _ q
  change e.onWire ((T.product.action J).act (T.here y z) _) = e.tower.D.eval z (e.onWire (T.axis j q))
  rw [T.product.act_axis]
  by_cases ne : j = y
  · rw [ne, T.here_self, hy]
    refine (hy _).trans ?_
    rw [← T.D.eval_incl]
    exact (cp.eval z q.property).symm
  rw [T.here_ne ne, RightAct.act_one_app]
  exact ((hh j ne q).2 z).symm

end Realization
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
