module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.BoilerPrices
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPrices
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.Valid.Realize

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Component
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Compare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal
/-!
# Pricing API proof
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Shadow

lemma Wires.Engine.Valid.exists_boiler {G : Ground} {A : Arena G} {k : Type} [Field k]
    {W : Wires A k} {R : Arith} {e : W.Engine R} (he : e.Valid) :
    ∃ b : W.Boiler R, b.Valid := by
  refine ⟨⟨fun X => (e.form X).rep,e.scalar,e.gen.map⟩, ?_⟩
  exact {
    aid := e.gen.map_aid
    seq := fun _ _ => e.gen.map_seq _ _
    add := fun _ _ => e.gen.map_add _ _
    scalar := he.scalar
    rank := he.rank_gen
    pole := fun {X Y f} h => by
      change (e.form X).rep.form.pole (e.form Y).rep.form (e.gen.map f) = _
      simpa using he.pole h }

variable {R : Arith}

public theorem tariff (ℓ : R.TorsionLength)
    (hl : ∀ (X : R.C) [Arith.IsTorsion X], ℓ X ≤ R.deg X) : ℓ.Tariff where
  le := ℓ.pole_le_total hl
  seq := ℓ.pole_seq
  aid := ℓ.pole_aid_sup
  modular M N := by rw [add_comm]; exact ℓ.deg_sup_add_deg_inf M N
  whisker hf N := by rw [ℓ.pole_wr hf N,mul_comm]

theorem degLength_full : R.degLength.FullTariff where
  toTariff := tariff _ (by intros; simp)
  full := Arith.degLength_pole

public theorem proveHavePricing [HaveDiffuse] : HavePricing where
  tariff ℓ h := tariff ℓ h
  full R := ⟨_,degLength_full⟩
  priced _ _ := by apply degLength_full.priced
  carries _ _ _ t := by apply t.carries
  pool h := {
    pricedEngine := by
      intro _ _ R _ he
      obtain ⟨_,hb⟩ := he.exists_boiler
      exact h.priced hb degLength_full
    pricedWire hp _ hx := h.priced_wire hp hx
    fee hb htb _ t := ⟨h.carries_fee hb htb t, h.toSound.agrees_fee hb htb t⟩ }

end OAI.NumberTheory.Langlands.FundamentalCurve
