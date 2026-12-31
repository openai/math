module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Qualified.Furnish
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Recording

/-! # Pay valuable sheets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open _root_.Filter

open Author

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable {b : Album x U} {a : b.Snap}

open PIT

variable [Serre.Available.{0}]

omit [GenericKit] in
private lemma worth
    {D : Type} {M : Machine I} {o : Office M D} {s} {r} (law : o.Rules s r) :
    (air s o.lamp).ν ((o.airRoom s r false).defect (o.airRoom s r true)) =
      ENNReal.ofReal (len _ ((o.reader s.U).obj r)) := by
  have e := (air s o.lamp).ν_iso (iso_defect law.good.sq).some
  rw [law.good.sq_hi, law.good.sq_lo] at e
  exact e.symm.trans (ν_light ..)

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig}

namespace Qualified
variable (h : Qualified patch z X)
include h

variable [Period.TillKit] [Teller.DepositLaw]
  [WagesLaw] [HarborCore] [OpenWater]

theorem balance : Balance z X := by
  intro q v
  have s := h.served.sent
  have l : (post z X).Rules (watch z).s₀ q := s.laws.rules v
  refine ⟨l, ?_⟩
  have aboard : Aboard (watch z).s₀ (watch z).a.lamps := s.fluent.aboard
  have an := aboard.sail.anchor
  obtain ⟨_,b⟩ := h.hired.bounded (h.hired.valid v.live)
  have k := worth l
  exact Vigil.record h.hired.authorized b an (HarborCore.reckon an)
    v.swarm ⟨_, l.auth⟩
    (fun _ r => ⟨l.airClaim_eq false r, l.airClaim_eq true r⟩)
    ((len _).nonneg _) k

end Qualified
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
