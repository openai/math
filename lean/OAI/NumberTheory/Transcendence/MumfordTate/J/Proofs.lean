module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueSupply
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Theorem
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Theorem
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Supply
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoNode
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalNode
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AlgorithmJInputs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Supply
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ModelTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.J.AdelicExpression

/-! # Assembly: the adelic image and adelic lift theorems
on the geometric systems -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Effective Deep Groups

namespace J

theorem PackageSupply.assemblyStep
    [AlgorithmA] [AlgorithmJInputs] [G.ModelTheorem] (e : E.Supply) :
    PackageSupply := by
  intro pp _
  have g := G.ModelTheorem.final pp
  have a := AlgorithmA.geometricAlgorithm pp
  exact {
    algorithm := a.algorithm
    byPeriod := a.byPeriod
    closed := g.toGeoClosed
    comparison := g.comparison
    frobenius := ⟨_,g.classes⟩
    deRham := g.deRham
    etOrbit := (e pp).1
    eAlgorithm := AlgorithmA.eAlgorithm pp
    geometric := AlgorithmJInputs.inputs pp
  }

theorem Theorem.assemblyStep [AbsoluteComparison] [PiCoverageTheory]
    (d : PackageSupply) (j : PackageTheorem) :
    Theorem where
  toPackage := j _ _ (d comparisonPP)
  lattice X hx := PiCoverageTheory.mhs ((d comparisonPP).comparison X hx).mhs

theorem Uniqueness.assemblyStep [AbsoluteComparison] (i : IntrinsicSupply)
    (f : Functorial) (t : TensorFunctorialityInput) : Uniqueness :=
  ⟨i comparisonPP,f,t⟩

end J

namespace JLift

theorem Theorem.assemblyStep [AbsoluteComparison]
    (d : J.PackageSupply) (u : SupplyGeo)
    (j : J.Theorem) (m : GlobalLiftTheory) :
    Theorem := by
  have ev : Every (Geometric comparisonPP) := m _ _ (d comparisonPP) (u comparisonPP)
  refine ⟨?_,ev⟩
  intro K _ n _ _ X hx hs
  have h := (j.result X hx).description 1
  rw [J.framed_one] at h
  obtain ⟨r,hr⟩ := h hs
  exact ⟨r,hr,ev X hx r hr⟩

end JLift

end OAI.NumberTheory.Transcendence.MumfordTate
