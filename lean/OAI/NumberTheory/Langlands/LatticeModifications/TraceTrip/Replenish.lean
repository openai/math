module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Gild.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Procure

/-!
# Stock using points of a chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

open Moray Wall Filigree Gild AG AG.Space

variable {r : Reservoir} (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  {Q : (s.g.shape s.g.base).Center}

/-- Replace the cache in a request measurement without changing tokens,
so as to use points from the given chart. Any sufficiently inclusive
finite new cache works. Through a sheet (`sheet_of_stock`),
this lets us use such point stencils right at the measurement.

Variant on `Exhibit.procure` for a single row. -/
lemma replenish {t : Locker.Request Q} {p X}
    (stock : TraceCharge.Stock r s t p X)
    (fare : Gild.Fare s.g)
    {C : (s.g.shape s.g.base).Center} {A : Type} [CommRing A]
    (a : C.Charts A) (map : A →+* s.P.l.field.W) (mask : C.Masks s.P.l.field.W)
    (proper : a.Proper)
    (chart : (t.salon p X).W = C.showplace _ _ (stageBeta s.g) a map mask) :
    ∃ Y₀ : Set (Root s.g), Y₀.Finite ∧ ∀ Y, Y₀ ⊆ Y → Y.Finite →
      TraceCharge.Stock r s t p Y ∧
      ∀ D v th, ((t.salon p Y).pantry.district D v).Cut
        ⟨jewelGem s.g C a map mask v, th⟩ := by
  obtain ⟨Y₀,fin₀,gem⟩ := fare.jewel C a map mask proper
  refine ⟨Y₀,fin₀,fun Y sub fin => ?_⟩

  have ok (v) : (jewelGem s.g C a map mask v).Cut ((t.salon p Y).L.toll v) Y := by
    have c : (jewelGem s.g C a map mask v).Cut ((t.salon p Y).L.toll v) Y₀ := by
      unfold Salon.L
      rw [show (t.salon p Y).W = (t.salon p X).W by cases t <;> rfl, chart]
      exact gem _ _
    refine ⟨c.mono, fun i => ?_, c.pays, c.sweep⟩
    obtain ⟨y,h,m⟩ := c.lit i
    exact ⟨y,sub h,m⟩
  constructor
  · refine ⟨stock.valid, Billet.restock stock.salon fin (fun v => ⟨_,inferInstance,_,ok v⟩), ?_⟩
    cases t <;> exact stock.fest
  · intro D v th
    change (jewelGem s.g C a map mask v).Cut ((t.salon p Y).L.toll v) (t.salon p Y).Y
    rw [Billet.stock_Y]
    exact ok v

end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip
