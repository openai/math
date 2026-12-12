module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ConjJump
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodConj
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # Complex conjugation, topological and via comparisons -/

public section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Groups

variable {k : Type} [Field k] {s t : k →+* ℂ}

local notation "κ" => Complex.conjAe.toRingEquiv

lemma conj_pt (h : (κ).toRingHom.comp s = t) : (Sp.pt s).conj = Sp.pt t := by
  change (Sp.pt s).map (κ).toRingHom = _
  subst t
  simp

variable [Geo.Comparison]

namespace Cell.Frames

variable {X : Cell (SchFT k)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
  (a : X.Frames s i n) (b : X.Frames t i n) (h : (Sp.pt s).conj = Sp.pt t)

/-- The bridge at complex conjugation: topological conjugation
in Betti coordinates. In particular for identical frames at a
real embedding, this describes the jump. -/
theorem conj_bridge (hd : a.d = b.d) :
    (b.period⁻¹ * twist κ a.period).val =
      (LinearMap.toMatrix a.b b.b (X.conjB h ℚ i).toLinearMap).map (algebraMap ℚ ℂ) := by
  let w (j) := X.castB _ i ℚ ℂ (X.conjB h ℚ i (a.b j))
  have e : Expresses (twist κ a.period).val w b.dc := by
    refine (((a.expresses_period).map (X.conjB h ℂ i).toLinearMap).mapₛₗ
      (X.barB t i)).congr ?_ ?_
    · intro j
      rw [LinearEquiv.coe_coe, bc, ← castB_conjB, barB_castB]
    · intro j
      rw [LinearEquiv.coe_coe, dc, barB_conjB_period, hd]
      rfl
  exact (e.trans b.expresses_period.inv).unique
    ((Expresses.toMatrix a.b b.b (X.conjB h ℚ i).toLinearMap).mapₛₗ
      (X.coeffB _ i (algebraMap ℚ ℂ))) b.formsBasis_bc.linearIndependent

include h in
lemma rat_conj_bridge (hd : a.d = b.d) :
    IsRationalPoint ℚ (b.period⁻¹ * twist κ a.period) := by
  rw [isRationalPoint_gl_iff, a.conj_bridge b h hd]
  exact isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩

end Cell.Frames

theorem MumfordTate.ConjJump.assemblyStep : ConjJump where
  rat r h := r.rat_conj_bridge r (conj_pt h) rfl

end OAI.NumberTheory.Transcendence
