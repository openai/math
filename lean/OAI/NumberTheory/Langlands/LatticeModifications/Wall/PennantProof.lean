module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pennant
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Coordinate

/-!
# The panel relation from coordinates

The fan sets the `U` weight and normal-coordinate weights with ratio
giving speed. We invert the sign convention on price coordinates on
legs to recover the classes in the cotangent block calculation.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Tangent
variable {R : Roster} {S : Shape R}

lemma Fan.density_pos (f : Fan S) (j) : 0 < f.w.D / f.w.b j :=
  Nat.div_pos (Nat.le_of_dvd f.w.posD (f.w.dvd j)) (f.w.pos j)

lemma Fan.speed_mul_slope (f : Fan S) (j) :
    f.speed j * f.unitSlope = 1 / ((f.w.D / f.w.b j : ℕ) : ℝ) := by
  change ((f.w.b j : ℝ) / f.W) * ((f.W : ℝ) / f.w.D) = 1 / ((f.w.D / f.w.b j : ℕ) : ℝ)
  rw [Nat.cast_div (f.w.dvd j) (by exact_mod_cast (f.w.pos j).ne'),
    div_mul_div_cancel₀ f.W_pos.ne',one_div, inv_div]

namespace Ordnance.PeakBody

variable {A : Ordnance S} {f : Fan S} (X : A.PeakBody f)

lemma hrz_signed (j : S.Panel) :
    X.farm.hrz (S.signed (Pi.single j 1)) = wt ((S.panelLine j).pull X.one) := by
  rw [Farm.hrz, Special.hrz_signed_formula _ X.level, Shape.signed_signed]
  simp [Pi.single_apply]
  rfl

lemma pennant (law : CotangentLaw) (rule : CoordinateRule R.k)
    (hr : S.RankOne) (coords : X.Coordinates) : X.Pennant := by
  intro M ξ x hξ hx
  obtain ⟨u,c,hp,hc⟩ := coords
  exact cotangent_dzero law rule hr X.one (hξ.trans X.xi_eq)
    (fun j => (hx j).trans (X.hrz_signed j)) f.density_pos f.speed_mul_slope u X.Eiso c hp hc

end Ordnance.PeakBody

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
