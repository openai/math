module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Kummer
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Companion
public import OAI.NumberTheory.RankCircuits.XL.Auto.SectAct

/-!
# Actions on Kummer classes and sections

Choose a compatible action on V. The compatibility, expected for the
action induced on radicals, captures all that will be needed.

Use epsilon so we have an action before establishing compatibility.
For sections we use Auto for the action.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

variable {p : Primes}

/-- Compatibility for the action on V: move representatives via X. -/
def Respects (A : CV →* AddMonoid.End (V p)) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃w : V p⦄ ⦃f : X⦄, Rep n w f → ∀ a : CX,
    Rep n (A (cxCV a) w) (a • f)

def companionV (p : Primes) : CV →* AddMonoid.End (V p) :=
  Classical.epsilon Respects

instance : DistribMulAction CV (V p) :=
  .compHom _ (companionV p)

lemma companionV_apply (a) (w) : companionV p a w = a • w := rfl

instance : SMulCommClass CV ℤ_[p] (V p) :=
  ⟨fun a r w => Primary.map_smul (companionV p a) r (V.torsion w)⟩

instance : DistribMulAction QG (V p) :=
  .compHom _ (Duo.rat cyclHat)

lemma rat_smul (g : QG) (w : V p) : Duo.rat cyclHat g • w = g • w := rfl

instance : SMulCommClass QG ℤ_[p] (V p) :=
  ⟨fun g r w => smul_comm (Duo.rat cyclHat g) r w⟩

/-- GQ action on sections. -/
def viaGalois (p : Primes) : GQ →* Module.End ℤ_[p] (Sect (V p)) :=
  Sect.act ℤ_[p] cyclHat (V p)

instance : DistribMulAction GQ (Sect (V p)) :=
  .compHom _ (viaGalois p)

lemma viaGalois_apply (σ) (s) : viaGalois p σ s = σ • s := rfl

instance : SMulCommClass GQ ℤ_[p] (Sect (V p)) :=
  ⟨fun σ r s => map_smul (viaGalois p σ) r s⟩

instance : SMulCommClass GQ GA (Sect (V p)) :=
  ⟨Sect.act_shift ℤ_[p] cyclHat (V p)⟩

instance : SMulCommClass GA GQ (Sect (V p)) := .symm ..

end OAI.NumberTheory.RankCircuits.XL.Analytic
