module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.LMS.SolarDefs

/-! Local-charge interface. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
open Filter
open scoped Topology

variable {R : Arith} [LMS.CompletionTheory.{0}]

/-- Busemann charge along indicator rays; absolute rank units
(used only at unit-weight places). -/
structure Halo (v : R.Place) where
  ray (A : Row R.B) : A.bdl.Cut → ℝ → v.system A
  value (A : Row R.B) : A.bdl.Cut → v.system A → ℝ
  limit (A : Row R.B) (u) (z) :
    Tendsto (fun t => A.dim *
      ((dist (ray A u t) 0 ^ 2 + dist z 0 ^ 2 - dist (ray A u t) z ^ 2) / (2*t)))
      atTop (𝓝 (value A u z))
  act {A B : Row R.B} (e : A.Iso B) (u) (t) :
    ray B (e.bdlGen.hom.push u) t = v.system.act e (ray A u t)
  extend (A B : Row R.B) (u : A.bdl.Cut) (t) :
    ray (A * B) (Sb.tensor u ⊤) t = v.system.mul (ray A u t) 0
  cross (A B : Row R.B) (x : v.system A) (y : v.system B) (hy : v.system.Centered y) :
    dist (v.system.mul x (0 : v.system B)) (v.system.mul (0 : v.system A) y) ^ 2 =
      dist x 0 ^ 2 + dist y 0 ^ 2

namespace Halo

variable {v : R.Place} (h : Halo v)

/-- Busemann finite comparison. -/
def test (A : Row R.B) (u : A.bdl.Cut) (z : v.system A) (t : ℝ) :=
  A.dim * ((dist (h.ray A u t) 0 ^ 2 + dist z 0 ^ 2 - dist (h.ray A u t) z ^ 2) / (2*t))

theorem tendsto (A : Row R.B) (u : A.bdl.Cut) (z : v.system A) :
    Tendsto (h.test A u z) atTop (𝓝 (h.value A u z)) := h.limit ..

theorem match_value {A B : Row R.B} {u : A.bdl.Cut} {u' : B.bdl.Cut}
    {z : v.system A} {z' : v.system B}
    (dim : A.dim = B.dim)
    (ray : ∀ t, dist (h.ray A u t) 0 = dist (h.ray B u' t) 0)
    (norm : dist z 0 = dist z' 0)
    (dist : ∀ t, dist (h.ray A u t) z = dist (h.ray B u' t) z') :
    h.value A u z = h.value B u' z' :=
  tendsto_nhds_unique ((h.tendsto A u z).congr' (show h.test A u z =ᶠ[atTop] h.test B u' z'
    from Eventually.of_forall fun t => by rw [test, test, dim, ray, norm, dist])) (h.tendsto ..)

theorem value_zero {A : Row R.B} {u : A.bdl.Cut} {z : v.system A}
    (eqn : ∀ t, dist (h.ray A u t) z ^ 2 = dist (h.ray A u t) 0 ^ 2 + dist z 0 ^ 2) :
    h.value A u z = 0 := by
  refine tendsto_nhds_unique (h.tendsto ..) ?_
  unfold test
  simp [eqn]

theorem value_nonneg {A : Row R.B} {u : A.bdl.Cut} {z : v.system A}
    (le : ∀ t, dist (h.ray A u t) z ^ 2 ≤ dist (h.ray A u t) 0 ^ 2 + dist z 0 ^ 2) :
    0 ≤ h.value A u z := by
  refine ge_of_tendsto (h.tendsto ..) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact mul_nonneg A.dim_pos.le (div_nonneg (sub_nonneg.mpr (le t)) (by positivity))

end Halo
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
