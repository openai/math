module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadCover
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian

/-!
# Comparison systems on the universal cover of a marked spread
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread

open Groups MvPolynomial Function

variable (W : MarkedSpread)

/-- Core system data: comparison in a marking on the universal
cover, and connection matrix. Columns: ∇ = d + conn.

De Rham frame is global. `fiber t` includes the Hodge torus (see
`Groups.Hodge.Defs`). No properties imposed here. -/
@[ext]
structure System (n : Type) [DecidableEq n] [Fintype n] where
  fiber : W.Cover → RSys ⊤ HT n
  connection : Matrix n n Ω[W.A⁄W.E]

theorem coord_injective : Injective W.coord :=
  fun _ _ h => AlgHom.ext fun _ => by rw [← W.aeval_poly, ← W.aeval_poly, h]

@[simp]
theorem coord_val : W.coord W.A.val = W.generic := rfl

/-- Inverse to coordinates. -/
def pointOf (x : W.locus) : W.Pt := x.property.choose

@[simp]
theorem coord_pointOf (x : W.locus) : W.coord (W.pointOf x) = x.val :=
  x.property.choose_spec

/-- Location of a point in the cover, as homomorphism. -/
def pointAt (t : W.Cover) : W.Pt := W.pointOf (W.π t)

@[simp]
theorem coord_pointAt (t : W.Cover) : W.coord (W.pointAt t) = (W.π t).val :=
  W.coord_pointOf _

@[simp]
theorem pointAt_origin : W.pointAt W.origin = W.A.val :=
  W.coord_injective (by rw [coord_pointAt, π_origin]; rfl)

theorem aeval_poly_pointAt (t : W.Cover) (a : W.A) :
    aeval (W.π t).val (W.poly a) = W.pointAt t a := by
  rw [← W.coord_pointAt, W.aeval_poly]

theorem pointAt_surjective : Surjective W.pointAt := by
  intro x
  obtain ⟨t, ht⟩ := W.surjective ⟨W.coord x, x, rfl⟩
  exact ⟨t, W.coord_injective (by rw [coord_pointAt, ht])⟩

theorem continuous_pointAt (a : W.A) : Continuous (fun t => W.pointAt t a) := by
  simp_rw [← W.aeval_poly_pointAt]
  exact (PolyImplicit.contDiff_aeval _ (n := 0)).continuous.comp
    (continuous_subtype_val.comp W.π.continuous)

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread
