module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Whisper
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.QuantAPI.QuantClosure

/-! Single program reading: closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

universe u v

public theorem Accounts.hear {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    {bank : Bank S} {X : Hall.{u} S} {Y : Hall.{v} S}
    {L : Type} [GeneralizedBooleanAlgebra L] {d : Deal X Y L}
    {g : Booth X} {h : Booth Y}
    (a : d.Accounts bank) (hg : g.Good) (hh : h.Good) :
    d.Audible bank g h := by
  have := QuantAPI.proved
  exact a.audible hg hh

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
