module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Prism
public import OAI.NumberTheory.Langlands.ResidueGal
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.ArithmeticGeometry.Langlands.CpUnram
public import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.PrismProof
import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.MirrorProof
import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Delta
import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.FiberClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ObtainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BareClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FringeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure

/-! # Concrete activation of the discrepancy -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open ArithmeticGeometry.Langlands

open scoped AG.Concrete Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
  (hp : ∀ x : k, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)

theorem vitrine : Discrepancy p k hp := by
  have := AG.chowField k p
  refine discrepancy_of_mirror ?_ (Concrete.bare_lantern p k hp 2 (by decide) Unit σ)
  refine mirror_of p k hp (fun {_ _} b {_} hl => fiber p k hp b hl) (delta p k) ?_
  intro d h
  obtain ⟨s, h⟩ := h
  intro a t m r
  have := Concrete.activateObtain p k 2 Unit
  exact Obtain.line σ d s h r

/-- Specializing to residue field of the tilt. -/
theorem vitrine_here :
    Discrepancy p (resField (Tilt p (Cp p))) (CpUnram.periodic p) := by
  exact vitrine p _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
