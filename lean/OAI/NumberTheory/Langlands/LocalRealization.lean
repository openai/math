module

public import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactCForm
public import OAI.NumberTheory.Langlands.LocalExactTensor

/-!
# Realizing points of completions by forms

Interface: given a tensor local category, there is a length-preserving
extension realizing every point of the original completion as a form.
If starting scalar, target stays scalar.
For generality beyond this scalar conclusion the concrete ultrapower
can be used.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands Geometry.Langlands

universe u

variable [GenericSeed.{u}]

def AF.LocalExact.Realizes {C D : Ac.{u}}
    [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
    {F : AF C D} (h : F.LocalExact) (k : F.Scales 1) : Prop :=
  ∀ {P : FG C} (x : CForm P),
    ∃ L : LForm (h.fg k P), Finish.mk L = h.cform k x

structure Realization (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C] where
  D : Ac.{u}
  [abel : Abel D]
  [tau : TauDepth D]
  [measured : Measured D]
  [core : LocalCore D]
  [tensor : SemTensor D]
  [tail : TailTensor D]
  [complete : LengthComplete D]
  scalar : Subsingleton (Eval C) → Subsingleton (Eval D)
  F : STFun C D
  h : F.LocalTensor
  k : F.Scales 1
  realizes : h.Realizes k

namespace Realization
attribute [instance] abel tau measured core tensor tail complete

variable (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C]

instance [Subsingleton (Eval C)] (r : Realization C) : Subsingleton (Eval r.D) :=
  r.scalar inferInstance

end Realization

class RealizationKit where
  get (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LengthComplete C] : Realization C

end OAI.NumberTheory.Langlands
