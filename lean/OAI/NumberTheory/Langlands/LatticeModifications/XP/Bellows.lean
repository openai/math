module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Fireplace
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Moonlight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationCrop
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DialGlass
import OAI.NumberTheory.Langlands.TrussProducer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip.Electrode
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Irrigate
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tarmac

/-!
# Solver activation for XP

For clip we seek resolution jointly. Both bare and XP cooperate with
the same Turnip, so apply the solver to the pair.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission
open scoped DG.Graph.Rep.JointInstances

section
open _root_.CategoryTheory

variable {I : Type} {M : Machine I} {G : Grove M}
  {C D : Type} [Category.{0} C] [Category.{0} D]
  {X : G.graph.Rep C} {Y : G.graph.Rep D}

private theorem plantsPair [Preadditive C] [Preadditive D]
    (h : G.Plants X) (k : G.Plants Y) : G.Plants (X.pairRep Y) where
  same x y e := Prod.hom_ext (h.same x y e) (k.same x y e)
  id x e := Prod.hom_ext (h.id x e) (k.id x e)
  seq x y z e := Prod.hom_ext (h.seq x y z e) (k.seq x y z e)
  sums x y e := by
    apply Prod.hom_ext
    · change _ = (CategoryTheory.Prod.fst C D).map (∑ i, (X.pairRep Y).map (x i))
      rw [Functor.map_sum]
      exact h.sums x y e
    · change _ = (CategoryTheory.Prod.snd C D).map (∑ i, (X.pairRep Y).map (x i))
      rw [Functor.map_sum]
      exact k.sums x y e

private theorem copPair {T} (h : G.Cooperates X T) (k : G.Cooperates Y T) :
    G.Cooperates (X.pairRep Y) T where
  unit x e := (isIso_prod_iff C D).mpr ⟨h.unit x e,k.unit x e⟩
  agrees x y e := Prod.hom_ext (h.agrees x y e) (k.agrees x y e)

end

variable [OpenWater] [Service] [CanvasLaw] [CastLaw]

section
variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {p : x.Buttons}
    {s : ℕ → ℕ} {t : Narrow x} {F : Face} {a : ℚ} {m : S.Records}
    (g : t.Backed U F a m p s)
include g

local notation "T" => Turnip.volts (x.lamp m) (m.station U F)

omit [CanvasLaw] in
private theorem cooperates :
    (t.bill U F a m).GreenThumb T ∧
    (T).Strong ((x.stage U).hedge m F) ((x.stage U).hedge m F).guard False := by
  let l := g.life
  let f := g.choose_spec
  let o := t.office F a m
  let r := l.sent.fluent.regular
  have moon : (t.bill U F a m).Moonlight o.toViewer :=
    Playbill.moonlight_monitor l.polished.toStocked f.aboard.pad o l.sent.laws
      (o.monitor _ l.sent.laws.rules) r.toRates
      (fun w c h => (r.stretch w c h w (r.white h) le_rfl).2)
  constructor
  · exact moon.green l.polished.toSetup l.polished.basic.heading f.aboard
      (fun _ _ v => v.green) (fun _ _ h => h)
  · exact Turnip.volts_strong f.aboard.toFoundation f.floor f.age.hedge_basic.bank rfl

public theorem feeGreen (z : Seal.Mode) :
    let B := t.bill U F a m
    B.grove.Green ((B.scene (wedge F a).cone).gen z) :=
  let ⟨thumb,strong⟩ := cooperates g
  let f := g.choose_spec
  g.life.polished.toProduction.green z thumb f.age.hedge_basic f.age.hedge_soil strong

variable [Bare.Hand] [ZenithLaw]

private theorem solventPair (c z) :
    ∃ r q, ((x.stage U).hedge m F).Solvent
      ((((x.scene U F m).gen c).curry r).pairRep (((t.scene U F a m).gen z).curry q)) := by
  let b := g.choose_spec.age
  have X := (ZenithLaw.polished b).toProduction
  have Y := g.life.polished.toProduction
  -- As in ../Ampacity for bare, here starting from Age.
  have left : ((x.stage U).bill F m).GreenThumb T :=
    (Playbill.moonlight_glass rfl b.clearView.glass fun _ _ e => b.clearView.bounded <|
      (X.toStocked.lit e).valuable b.aboard.pad X.basic.heading).green
      X.toSetup X.basic.heading b.aboard (fun _ _ v => v.green) (fun _ _ e => e)
  obtain ⟨right,strong⟩ := cooperates g
  exact ⟨X.quiet c,Y.quiet z,{
    toBasic := b.hedge_basic
    toSoil := b.hedge_soil
    plants := plantsPair (.curry _ (X.plants c)) (.curry _ (Y.plants z))
    turnip := ⟨_,copPair (.curry _ (left.cop X c)) (.curry _ (right.cop Y z)),strong⟩
  }⟩

end

public theorem sweep [Bare.Hand] [ZenithLaw] : Sweep where
  boost i g a b j cf z :=
    let w := feeGreen g.right z
    ⟨w.quiet,(i.shelters ((Years.stage _ _).retains a.decks b.decks j cf
      (.of_forall fun _ _ _ _ _ _ _ => trivial)) a.hedge_soil.role w.solvent).resolves⟩
  clips {_ _ _ _ _ _ x _ _ _ _ _ π _ _ F _ m} g := by
    have v := x.clips_valid π F m
    refine ⟨⟨⟨Heart.truss _ π⟩,v⟩,fun c z => ?_⟩
    obtain ⟨r,q,h⟩ := solventPair g.left c z
    exact ⟨r,q,(v.shelters g.toChoir.slack h).resolves⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP
