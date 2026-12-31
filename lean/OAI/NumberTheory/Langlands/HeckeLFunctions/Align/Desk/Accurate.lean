module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Match

/-!
# Metered transfers: input API
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open Forms
variable [Points B.k] [AddCommMonoid P] [LE P]

public section

/-- Compatibility of prices. -/
structure Accurate (d : Desk L ι J K b P) (m : Metering K) (ℓ : L.H.TorsionLength) : Prop
    extends d.Ready where
  meter : m.Valid
  tariff : ℓ.Tariff
  budget : ℓ.BudgetLaw L.scalarHom
  injective {X f} : f ∈ d.m.placed X → Function.Injective f
  embeds {X f} : f ∈ d.m.placed X → (X.h.meter L.scalarHom).Embeds K.meter f
  perp {X f} : f ∈ d.m.placed X → ∀ x, (X.h.meter L.scalarHom).rat x →
    m.perp (f x) = X.h.form.fee L.scalarHom ℓ x

variable {d : Desk L ι J K b P} {X : L.Spool}
variable {m : Metering K} {ℓ : L.H.TorsionLength}

omit [Points B.k] in
lemma Ready.place (h : d.Ready) (hx : X.Pos) : ∃ f, f ∈ d.m.placed X := by
  obtain ⟨f,hf,_⟩ := h.market.display hx ∅ (Set.empty_subset _) (by simp)
  exact ⟨f,hf⟩


namespace Accurate

variable (h : d.Accurate m ℓ)
include h

lemma regular (hx : X.Pos) : (X.h.meter L.scalarHom).Regular := by
  obtain ⟨f,hf⟩ := h.toReady.place hx
  have := h.meter.regular
  exact (h.embeds hf).regular

lemma carries (hx : X.Pos) :
    (X.h.meter L.scalarHom).Carries (X.h.meter L.scalarHom).height := by
  obtain ⟨f,hf⟩ := h.toReady.place hx
  have := h.regular hx
  have : K.meter.Carries K.meter.height := h.meter.total
  exact (h.embeds hf).carries (fee' := K.meter.height) (fun _ => (h.embeds hf).height)

end Accurate

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
