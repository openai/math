module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate

/-!
# Crate currency

`Special` identifies the payments of scalar coupons, up to unit loss.
`Cleared` combines payment now with reserve versus higher fees in a schedule
(e.g. all admissible fees).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {g : I → Gear}
variable {S : Type*} {B : ∀ i, (g i).N} {p : Crate U g S B}


namespace Crate

/-- Depth-scaled ambient slice. -/
def slice (p : Crate U g S B) (t : ℝ) : Plate g B :=
  fun i => (p.stall i).slice t

/-- Scalar currency via the ordinary kernel. -/
structure Special (p : Crate U g S B) (K : Plate g B) (r : ℝ) : Prop where
  healthy : p.Healthy
  ker_pays {a} : p.Room a → p.Pays a K
  slice_full {t} : p.Deep t → p.Full (fun _ => t) (K ⊔ p.slice t)
  value {t} : p.Deep t → p.value (fun _ => t) = t*r

structure Cleared (p : Crate U g S B) (warm : (S → ℝ) → Prop) (a : S → ℝ)
    (E : Plate g B) : Prop where
  pays : p.Pays a E
  covers {b : S → ℝ} : p.Room b → warm b → a ≤ b →
    ∀ F, p.Pays b F → p.Below F E

end Crate
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
