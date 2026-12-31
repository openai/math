module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import OAI.NumberTheory.Langlands.ConeDefs

/-!
# Solar pairing API

For a solar map `R` from a cone, `R.dir x` is the direction in the target
and `R.J x` the corresponding concave charge. `[JTheory.{u}]` gives the
properties in `R.laws`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Filter
open scoped Topology
universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {G L : LMS C}

namespace Solar

variable (R : G.Solar L)

/-- Image direction via zero-based ray. Matches `EN.SunMap.dir`. -/
def dir {A} (x : G A) : Tits (L A) :=
  Classical.epsilon fun ξ => ∀ t : ℝ, 0 ≤ t → ξ.ray 0 t = R (dilate t x)

structure Laws : Prop where
  dir_ray {A} (x : G A) (t : ℝ) : (R.dir x).ray 0 t = R (dilate t x)
  dir_norm {A} (x : G A) : dist (R.dir x) 0 = dist x 0
  dir_cone (A) : ConeContraction (R.dir (A := A))
  J_eq {A} (x : G A) (z : L A) : R.J x z = -(R.dir x).busemann 0 z
  J_of_cone [L.Cone] {A} (x : G A) (z : L A) : R.J x z = pairing (R x) z
  rank {A} (x : G A) : rk (R x) = rk x
  J_seq {A} (x : G A) (z : L A) :
    Tendsto (fun t : ℝ => (t ^ 2 * dist x 0 ^ 2 - dist (R (dilate t x)) z ^ 2) / (2 * t))
      atTop (𝓝 (R.J x z))
  J_quad {A} (x y : G A) (z u : L A) :
    R.J x z - R.J y z - (R.J x u - R.J y u) ≤ dist x y * dist z u
  pairing_le {A} (x y : G A) : pairing x y ≤ R.J x (R y)
  J_self {A} (x : G A) : R.J x (R x) = dist x 0 ^ 2
  J_dilate {A} (x : G A) (z : L A) {t : ℝ} (ht : 0 ≤ t) :
    R.J (dilate t x) z = t * R.J x z
  J_zero_left {A} (z : L A) : R.J 0 z = 0
  J_zero_right {A} (x : G A) : R.J x 0 = 0
  J_shift_left {A} (x : G A) (z : L A) (t : ℝ) :
    R.J (shift x t) z = R.J x z + t * rk z
  J_shift_right {A} (x : G A) (z : L A) (t : ℝ) :
    R.J x (shift z t) = R.J x z + t * rk x
  J_act {A B} (e : Row.Iso A B) (x : G A) (z : L A) :
    R.J (G.act e x) (L.act e z) = R.J x z
  J_sum {A B} (h : Row.Same A B) (x : G A) (y : G B) (z : L A) (u : L B) :
    h.sum.dim * R.J (G.sum h x y) (L.sum h z u) = A.dim * R.J x z + B.dim * R.J y u
  J_mul [G.Pure] {A B} (x : G A) (y : G B) (z : L A) (u : L B) :
    R.J (G.mul x y) (L.mul z u) = R.J x z + R.J y u + (rk x * rk u + rk y * rk z)

namespace Laws

variable {R} {A : Row C} (h : R.Laws)
include h

theorem J_lip_left (x y : G A) (z : L A) :
    R.J x z - R.J y z ≤ dist x y * dist z 0 := by
  simpa only [h.J_zero_right, sub_zero] using h.J_quad x y z 0

theorem J_lip_right (x : G A) (z u : L A) :
    R.J x z - R.J x u ≤ dist x 0 * dist z u := by
  simpa only [h.J_zero_left, sub_zero] using h.J_quad x 0 z u

theorem J_le (x : G A) (z : L A) : R.J x z ≤ dist x 0 * dist z 0 := by
  simpa only [h.J_zero_left, sub_zero] using h.J_lip_left x 0 z

end Laws
end Solar

/-- See `jTheory` in JClosure. -/
class JTheory : Prop where
  laws {C : Ac.{u}} [Tensor C] [Rows C] {G L : LMS C} [G.Cone] (R : G.Solar L) : R.Laws

theorem Solar.laws [JTheory.{u}] [G.Cone] (R : G.Solar L) : R.Laws := JTheory.laws R

end OAI.NumberTheory.Langlands.LMS
