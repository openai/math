module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Readout
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.TransplantActual
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI.QuantClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

open Currency

universe u
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
  {M : Type} [GeneralizedBooleanAlgebra M] {x y : Hall.{u} S} {bank : Bank S}

attribute [local instance] QuantAPI.proved ValueAPI.proved PlotAPI.proved

public theorem Plays.canonical {d : Deal y x M} (h : d.Plays bank)
    {e : Booth x.batch} {f : Booth y.batch} (ge : e.Good) (gf : f.Good)
    {χ ψ} (qx : CQuoted e.station bank χ) (qy : CQuoted f.station bank ψ) (Ω) :
    ColorReading e.station f.station (imprint e f d.swap.batch) bank Ω χ ψ (d.color bank Ω ψ χ) ∧
    ColorReading f.station e.station (imprint f e d.batch) bank Ω ψ χ (d.color bank Ω ψ χ) := by
  refine ⟨?_, reading_ink h.batch h.accounts gf ge qy qx Ω⟩
  suffices d.swap.color bank Ω χ ψ = d.color bank Ω ψ χ by
    rw [← this]
    exact reading_ink h.swap.batch h.swap.accounts ge gf qx qy Ω
  rw [color, ← swap_batch]
  have b : d.batch.swap.Accounts bank := swap_batch d ▸ h.swap.accounts
  have one {v w} (hex : Currency.Quoted e.station bank v)
      (hfy : Currency.Quoted f.station bank w) :
      d.batch.swap.bill bank Ω v w = d.batch.bill bank Ω w v :=
    h.accounts.bill_swap b ⟨f,w,gf,hfy⟩ ⟨e,v,ge,hex⟩ Ω
  apply Complex.ext
  · exact congrArg₂ (· - ·) (one qx.1 qy.1) (one qx.2 qy.2)
  · exact (congrArg₂ (· + ·) (one qx.1 qy.2) (one qx.2 qy.1)).trans (add_comm ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
