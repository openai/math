module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Once
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.ScalarAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Spectrum.API
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Rules

/-! # Assemble Stern under Oriel and Orbit -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe _root_.Filter
open Supply PIT Emission Oriel XP
open scoped Ac

private theorem carve_pos
    [Spectrum] [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
    {w : (x.scene U F m).seed.Obj} {P b s X} {f : X ⟶ seed U F m c w}
    (h : Carve U b s c F m w P f) :
    Pos U F m c w P f := by
  obtain ⟨_,_,y,_,hb,hf,rfl⟩ := h
  have hy : 0 ≤ y := by obtain ⟨h,-⟩ := hf; exact h
  have k := hb.choose_spec
  filter_upwards [upper_live k.age.nonempty k.lit.pos hy] with q live e he
  subst q
  obtain ⟨_,_,v⟩ := Spectrum.sees hb hf e.good e.S e.p live
  exact v _ e.valid

theorem assembly [CastLaw] [Service] [OpenWater] [HarborCore]
    [MonocleAPI] [CanvasLaw] [DayLaw] [HoodAPI]
    [Spectrum] [Flight.OrbitAPI] :
    API where
  active hb c w :=
    let b := buoy hb c w
    { alive := alive hb c w
      tests := tests hb c w
      id := b.rule_id
      twin := b.rule_twin
      same := b.rule_same
      leads := b.rule_leads
      meet := b.rule_meet
      step := b.rule_step
      carve := carve_pos
      once := once_iff hb }

theorem scalarAssembly [CastLaw] [Service] [OpenWater] [HarborCore]
    [MonocleAPI] [CanvasLaw] [DayLaw] [HoodAPI] [Flight.OrbitAPI] :
    ScalarAPI where
  active hb c w := (buoy hb c w).scalarActive

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
