module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Pharos
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Trade
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteZephyr
public import OAI.NumberTheory.Langlands.AG.EQC.Freight

/-! # Mooring costs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable (c : S.Center) {l : ℕ} (h : S.Fits 1 l)
open uAtlas _root_.OAI.NumberTheory.Langlands.Witt

abbrev castOff := (S.runMap h).trans (S.slotMap 1 c.i)

abbrev west (b : c.a.Block) :=
  (packWest R.p R.k R.σ (S.room 1 c.i) b.val).pull (c.castOff h)

abbrev east (b : c.a.Block) :=
  (EQC.pull (c.castOff h)).obj (eastWind R.p R.k R.σ (S.room 1 c.i) b.val)

abbrev rigCost x := EPicR.pull (S.forgetMap h.le) (S.widthPrice x)

/-- Residual positivity data at sufficient level. -/
structure Mooring : Prop where
  weak {x} : S.ValidWidth x → rigCost h x ∈ (S.gd l).weak
  west (b : c.a.Block) : (c.west h b).obj.Funds R.p (rigCost h S.principal) (1/2)
  east (b : c.a.Block) : (c.east h b).Funds R.p (rigCost h S.principal) (1/2)

lemma freight_eq :
    (Pharos.rawWind c.trade h).withOne = EQC.freight (c.west h) (c.east h) := rfl

variable [ChartedAPI R.k] [ProperDescent R.k] [EQC.BudgetGraphAPI R.k R.p]

private lemma pay (m : c.Mooring h)
    {X : Space R.k} {G : GD X} {f} (α : G.Map (S.gd l) f)
    (x : Charted X) (y : Charted G.arr) (L : ELine G)
    (p : PennonPass (Pharos.rawWind c.trade h).withOne α L) :
    EPicR.pull α (rigCost h S.principal) + (1/4 : ℝ) • EPicR.cls L ∈ G.weak := by
  rw [c.freight_eq] at p
  exact EQC.freight_pass _ _ R.p α x y p (m.weak S.valid_principal) m.west m.east

variable {c} [CourtyardAPI R.k]

lemma Pharos.bank {T : Trait S} {n : ℕ+} {L : c.Latch T n}
    {h : S.Fits 1 L.level} {I : L.cloak.Hinge} {ι : Type} [Finite ι]
    (g : c.Pharos h I ι) (m : c.Mooring h) :
    L.Bank (1/4) :=
  have x := L.pol.toValid.sp_pqp.charted
  ⟨fun _ hw => GD.weak_pull _ (m.weak hw),
   pay c h m L.M.special.baseMap x (L.M.special.act.fresh.toAiry.arr x).1
    _ (g.pass c.trade)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
