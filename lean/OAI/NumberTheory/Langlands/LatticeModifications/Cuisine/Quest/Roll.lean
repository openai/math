module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Annual
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod

/-!
# Uniform bare wages when a head is shared

A strengthened form of `AnnualAnchor.ground`. Leaves the pitching law exposed
at given wage activation, instead of committing early to a hub payout.
When activations share the same unary head, their wage payments admit
one and the same bare baton.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Supply Mandate

variable [Serre.Available.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  {M : Machine I} {P : Site l y}

variable (r : Cab M P) (H : Head P) (d : Bool) (X : H.D.Rig) (w : Qty)
namespace Roll

abbrev axis := r.station (P.side d)
abbrev pay (n : ℕ) {Y : Fin n → I → Tokens} {E : Battery M} :=
  Sleeve.Voucher (Ym := Y) (G := E) (axis r d)
    (r.till H d X).deposit.teller.schedule w 0

abbrev jumps (n : ℕ) {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) :=
  RunsFee (axis r d) (axis r d).Open
    (bareOffice (P.side d) r.bare).duo (bareHead (P.side d))
    w 0 (fun j => Op.ofStep (f j))

abbrev count (_r : Cab M P) := S.clock.totalDim+1

structure Dividend (d : Bool) (X : H.D.Rig) (w : Qty) : Prop where
  payroll :
    ∃ bat : Sleeve.Baton M, bat.Stock (axis r d) w ∧
      ∀ {Y : Fin (count r) → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E},
        bat.Paid (axis r d) w f →
        pay r H d X w _ f ∧ jumps r d w _ f
  redeem {c : CurtainFor r} {g : ℝ} {j : ℚ} {wide : Qty → Prop} :
    Shines r c j → P.Clear g → 0 < j →
    (∀ z, wide z → P.F.White z → BoothWide P g j z) →
    ∀ {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {f : ∀ j, StepOp (Y j) E},
      pay r H d X w n f →
      Redeems (station r) ((recipe r c j).wage wide) w 0 f

end Roll

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Roll

structure Roll : Prop where
  stock d X w : (P.side d).Sunray w → Dividend r H d X w

lemma Roll.anchor {r : Cab M P} {H : Head P} (h : Roll r H) : Anchor r := by
  intro c g j wide shines clear pos ok d w ray
  obtain ⟨X,_⟩ := H.k.nonempty
  have t := h.stock d X w ray
  obtain ⟨bat,stock,use⟩ := t.payroll
  refine ⟨bat,stock,?_⟩
  intro _ _ _ paid
  exact ⟨(use paid).2, t.redeem shines clear pos ok (use paid).1⟩

open Lander Author
open scoped Ac

class RollLaw : Prop where
  ground
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    {U : UFrame I} {K : Ac.{0}} [Tensor K] {E : Costumer K}
    {σ : Script} {T : Lander.Plate l E σ}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Lander.Tape T D} {b : Album x U} {P : Site l y}
    {a : Year b P} {H : Head P} {c : Census} {g : Sovereign} :
    a.Active c g →
    H.Enough c g.min →
    (∀ Ω, 0 < Worth.mass Ω Ω → ∃ T σ, (Plot.mk H T Ω σ).Approved c g) →
    Roll a.cab H

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
