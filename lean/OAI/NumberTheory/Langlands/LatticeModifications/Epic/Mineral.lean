module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Rebate

/-!
Orchard economics of a minted capsule, raw and amplified.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open Pillar Mirror

variable {I : Type} {U : UFrame I} {g : I → Gear} {B : ∀ i, (g i).N} {σ : Type}

namespace Crate

structure Gilt (O : Orchard σ) (x : σ → ℝ) (p : Crate U g O.S B) : Prop where
  wide : O.wide x
  healthy : p.Healthy
  pay {a} : p.Room a → O.weak x a → p.value a = O.pay x a
  leak {a b r} :
    p.Room a → p.Room b → O.Valid a → O.Valid b →
    O.leak x a b r → p.value b - p.value a ≤ r

end Crate

variable [GenericKit.{0}] {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)] {sites : I → Type} {c : Capsule C sites}

/-- Gilt economics, giving special salary at any authenticated ordinary section. -/
structure Shipment.Mineral (U : UFrame I) (O : Orchard σ) (x : σ → ℝ) (s : Store sites O.S)
    (m : Shipment g B c) : Prop where
  gilt : (m.crate s U).Gilt O x
  salary (K) : Peak U c s K (O.gross x) →
    (m.crate s U).Special (m.ker K) (O.gross x)

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
