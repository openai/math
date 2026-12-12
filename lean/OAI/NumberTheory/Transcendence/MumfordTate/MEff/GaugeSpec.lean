module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Vertex
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiSchemeDefs
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import OAI.NumberTheory.Transcendence.Eff.MatrixSADefs
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Binders

/-!
# Semidecision for universal gauge laws

Interface for exhaustive finite testing on gauges.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module Matrix

namespace OAI.NumberTheory.Transcendence.Effective

variable {K : Type} [Field K] (s : K →+* ℂ)

/-- Displayed vertex; no simplicity required. -/
structure DGaugeVertex extends GaugeVertex s where
  [rep : CellRep X]
  [repIndex : ERep n]

attribute [instance] DGaugeVertex.rep DGaugeVertex.repIndex

namespace DGaugeVertex
variable {s}

@[implicit_reducible] def pack
    (X : Cell (SchFT K)) [r : CellRep X] (i : ℤ)
    {n : Type} [DecidableEq n] [Fintype n] [e : ERep n]
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) :
    DGaugeVertex s :=
  { toGaugeVertex := ⟨X, i, b⟩, rep := r, repIndex := e }

def Simple (v : DGaugeVertex s) : Prop :=
  SimpleIndex v.X.ι ∧ SimpleIndex v.n

lemma cover [CellEnum] (v : GaugeVertex s) :
    ∃ w : DGaugeVertex s, w.Simple ∧ w.toGaugeVertex = v := by
  obtain ⟨rep, h⟩ := CellEnum.simple v.X
  obtain ⟨e, he⟩ := SimpleIndex.exists_rep v.n
  exact ⟨pack v.X v.i v.b, ⟨h, he⟩, rfl⟩


instance [ERep K] : ERep (DGaugeVertex s) :=
  ⟨fun v => cellData v.X ∧ₑ getE v.i ∧ₑ finData v.n ∧ₑ getE v.b⟩

def gl (v : DGaugeVertex s) (g : Gauge s) := g.gl v.X v.i v.b

end DGaugeVertex

/-- Given any finite tuple of displayed vertices, semidecide validity
of semialgebraic conditions on all simultaneous gauge images. -/
class GaugeLaw : Prop where
  can : Can (EFIELD K, ALL s : K →+* ℂ, esaC (⇑s) ⟶ₑ
    EFIN α, INPUT v : α → DGaugeVertex s,
    ALL P : (∀ i, GL (v i).n ℂ) → Prop,
      esa P ⟶ₑ semi (∀ g : Gauge s, P (fun i => (v i).gl g)))

end OAI.NumberTheory.Transcendence.Effective
