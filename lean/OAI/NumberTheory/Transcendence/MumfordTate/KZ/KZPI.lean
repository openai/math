module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PI

/-!
# PI oracle on effective KZ representations

Shared node downstream of geometric comparison matrices over ℚ,
upstream of both the concrete KZ input/output theorem and the
computation over general number fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open KZ

class KZPI : Prop where
  oracle : Can (ALL (ι : Type) [Fintype ι] [ERep ι] (x : ι → ℂ),
    finData ι ⟶ₑ (INPUT i, kzFrac (x i)) ⟶ₑ PIOracle x)
  of_kz : Can (ALL z, kz z ⟶ₑ kzFrac z)
  eq : Can (ALL x y, kzFrac x ⟶ₑ kzFrac y ⟶ₑ getE (x = y))
  neg : Can (ALL z, kzFrac z ⟶ₑ kzFrac (-z))
  add : Can (ALL x y, kzFrac x ⟶ₑ kzFrac y ⟶ₑ kzFrac (x+y))
  mul : Can (ALL x y, kzFrac x ⟶ₑ kzFrac y ⟶ₑ kzFrac (x*y))
  inv : Can (ALL z, kzFrac z ⟶ₑ kzFrac z⁻¹)
  ops : Can (enumField periodField)
  lift : Can (ALL z, kzFrac z ⟶ₑ FIND w : periodField, w = z)

end OAI.NumberTheory.Transcendence.Effective
