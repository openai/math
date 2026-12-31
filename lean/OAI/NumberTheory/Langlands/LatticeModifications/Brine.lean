module

public import OAI.NumberTheory.Langlands.LatticeModifications.Duct
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Well.PressureBasic

/-!
# Deep well bumps on a larger compatible ordinary crown

API. Separation from the Duct interface allows lighter dependencies on
the transport side.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type}

abbrev Rise.sceneSMul (g : Rise l Unit) (s z) :
    SMul (l.roster Unit).JAll (g.scene s z).Strings :=
  (g.scene s z).stringAction.toSMul

attribute [local instance 2000] Rise.sceneSMul

namespace Crown
variable {g : Rise l Unit} {D : Diadem g} {z : g.Tags}

/-- Valid bump, reading a truncated well on all sites of this quake. -/
def Salts (k : Crown D) (W : Well (l.setting Unit) (g.scene g.base z)) : Prop :=
  ∃ a, k.province.O.Valid a ∧ ∀ x : (g.solo z).Pair,
    a (k.province.site _ x) =
      max (2 * W.height (fun _ => x.string false) (fun _ => x.label) / W.cap - 1) 0

end Crown

class BrineAPI (l : S.Scope p) : Prop where
  salting {g : Rise l Unit} {D : Diadem g} {z : g.Tags}
    {c : Census} (k : Crown D)
    (hc : c.Basic) (hk : c.accept k) (ho : g.Ordinary)
    (hz : D.Fits z) (hf : D.stamp.Funded)
    (w : Finset (Well (l.setting Unit) (g.scene g.base z)))
    (vw : ∀ W ∈ w, W.Valid ∧ W.w = .const 1) :
    ∃ D' : Diadem g, D'.Fits z ∧ D'.stamp.Funded ∧ D.floor = D'.floor ∧
      D.stamp.Duct D'.stamp ∧
      ∃ k' : Crown D', c.accept k' ∧ k.Unfurls k' ∧ ∀ W ∈ w, k'.Salts W

alias Crown.salting := BrineAPI.salting

end OAI.NumberTheory.Langlands.LatticeModifications
