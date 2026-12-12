module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.ShapeStatement
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.EngineSpec
import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.ShapeField
import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.ShapePrice
import OAI.NumberTheory.Transcendence.Tensor.Dual.Packet

/-!
# P2 chain obstruction: from the Engine

* `Scene`: Layout each sign's chain along an elevated rail, every
  second slot of the P5 geometry. Thus opposite bit sites all
  have the same midpoint, itself a slot.
* `Price.prices` (module and short name): pad with identity gates
  and zero-cost endpoint addressing. Apply shared P5 model analysis,
  using a more precise version of the price bound
  (`Five/Obs/Refined`), charging in terms of actual memory dimensions.
  Conclude packet cost below midpoint target budget.
* `Field`: finite embedding and joint-height hypotheses to positive
  Galois mass and affine height.
* Thus any pair contradicts engine impossibility.
-/

public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape

open Engine Tensor Dual Real
open scoped ComplexConjugate

theorem ChainObstruction.assemblyStep
    (engine : Impossibility) : ChainObstruction := by
  intro t K _ p
  apply engine t.scene
  refine {
    H := 3 * p.H
    L := p.L
    P := p.P
    Q := p.Q
    δ := p.δ
    A := fun i => inclQbar K (p.A i)
    ref := p.ref
    one_H := by linarith [p.one_H]
    one_L := p.one_L
    δ_pos := p.δ_pos
    δ_le := p.δ_le
    ref_budget := p.ref_budget
    save_budget := p.save_budget
    height := height_emb K p.one_H p.height
    house := ?_
    center := p.center
    size := p.size
    readout := p.readout
    cheap := ?_ }
  · intro g i
    exact (p.height.house (emb K g) i).trans
      (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [p.one_H]))
  · apply (often_emb K p.embeddings).mono p.density
    intro g hg sign
    obtain ⟨Z,h,fit⟩ := p.fits _ hg sign
    rcases fit with fit | fit
    · exact ⟨Z, prices h, fit⟩
    refine ⟨conj ∘ Z, auto_mem_packet (prices h)
      (Complex.conjAe.restrictScalars ℚ), fun i => ?_⟩
    change ‖emb K g (p.A (sign,i)) - conj (Z i)‖ ≤ _
    rw [← Complex.norm_conj, map_sub, starRingEnd_self_apply]
    exact fit i

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape
