module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle.SprayCurve
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Slight.MildUnit
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.BridgeGap
import OAI.AlgebraicGeometry.Langlands.CurveCriteria

/-! # A pointed curve -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Filter Berk Wall AG

variable {G : Ground}

structure Fount (F : FieldOver G) where
  A : AffinoidAlg F.K
  curve : IsCurve A
  z : A →ₐ[F.K] F.K

namespace Fount

variable {F : FieldOver G} (C : Fount F)

instance : IsDomain C.A := C.curve.domain

abbrev Spot := C.A →ₐ[F.K] F.K
abbrev Q := F.perf C.A
abbrev B := C.Q.B
abbrev ev := (F.eval C.z).app

lemma ev_le (x : C.B) : ‖C.ev x‖ ≤ ‖x‖ := Ban.norm_eval_le ..

structure Cover (D : Fount F) where
  map : C.A →ₐ[F.K] D.A
  finite : map.Finite
  inj : Function.Injective map
  over : D.z.comp map = C.z

abbrev Cover.move {C D : Fount F} (f : Cover C D) := (F.mapPerf f.map).app

lemma Cover.move_le {C D : Fount F} (f : Cover C D) (x) : ‖f.move x‖ ≤ ‖x‖ :=
  Ban.norm_map_le ..

lemma Cover.center {C D : Fount F} (f : Cover C D) (x) : D.ev (f.move x) = C.ev x := by
  change ((F.eval D.z).comp (F.mapPerf f.map)).app x = _
  rw [F.eval_mapPerf,f.over]

variable {ι : Type} {l : Filter ι} {D : ι → Fount F}

lemma slight_bridge {a b : ∀ i, (D i).B} (hb : Mild l b) (m : ℕ)
    (h : Slight l (a^m * (1 + a*b)))
    (c : Slight l (fun i => (D i).ev (a i))) : Slight l a := by
  have mb : Mild l (fun i => (D i).ev (b i)) := hb.mono (.of_forall fun _ => ev_le ..)
  have g : Slight l ((a*b)^m * (1 + a*b)) := by
    rw [mul_pow,mul_right_comm]
    exact h.mul (hb.pow _)
  refine Slight.of_pow (fun _ _ _ => NormPowClass.norm_pow_eq ..) (n := m) (h.mono ?_)
  filter_upwards [(c.mul mb).lt_one,g.lt_one] with i k e
  exact bridge_poly (A := (D i).A) (K := F.K) (a i) (b i) m (D i).z
    (show ‖(D i).ev (a i * b i)‖ < 1 by rw [map_mul]; exact k) e

end Fount
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
