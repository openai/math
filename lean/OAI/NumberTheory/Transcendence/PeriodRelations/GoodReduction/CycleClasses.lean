module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction.TateConjecture
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass

/-! Bridge to the CycleClass API. -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction

open CycleClass

universe u

variable {k E : Type} [Field k] [Field E] [CharZero E] {H : Coh.{u} k E} {c : H.C1}
    {tr : H.Trace}

theorem PositiveTheory.of_strong (h : H.Strong c tr) :
    PositiveTheory H c (H.cycle c) tr where
  toTheory := h.toTheory
  hyper_pow := by
    intro X hx conn d hd ι fi i emb
    obtain ⟨n,hn,he⟩ := h.hyper_pow hx conn hd (i.lineMap (PSpace.O1 _))
      ⟨_,inferInstance,i,inferInstance,by rfl⟩
    exact ne_of_eq_of_ne he (Nat.cast_ne_zero.mpr hn.ne')
  hyper_mix := by
    intro X hx conn d hd ι κ fi fk i emb f hf
    exact h.hyper_mix hx conn hd (i.lineMap (PSpace.O1 _))
      ⟨_,inferInstance,i,inferInstance,by rfl⟩ f hf

theorem Positive.of_strong (h : H.Strong c tr) : Positive H :=
  ⟨_, _, _, .of_strong h⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.GoodReduction
