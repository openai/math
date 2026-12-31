module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.AG.Rows

/-!
# Vertical reading

In actual price units. Defined also outside the admissible context,
by requiring a unique possible reading.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {D : Setting R}
  {O P : Layer S}

lemma Reading.Arrived.mono {r : Reading D O} {s : Reading D P} {t : unitBall F.K}
    {p : Pilot S F} {d : D.Stone} {x : O.space F.ring}
    (h : r.Arrived t p d x) (f : O.Map P) (hf : f.Reads r s) :
    s.Arrived (t ^ (f.e:ℕ)) p d (f.map.app x) where
  param := by
    rw [f.t]
    exact (map_pow (core.proj R.p F.ring).hom _ _).trans (congrArg (· ^ _) h.param)
  data := by rw [f.base,h.data,S.forget_forget]
  pick := by rw [← f.map.naturality,h.pick,← hf]; rfl

namespace Model

variable {T U : Trait S}

lemma Arrived.mono {M : Model O T} {N : Model P U}
    {r : Reading D O} {s : Reading D P} {t : unitBall F.K}
    {p : Pilot S F} {d : D.Stone} {x : M.space F.ring}
    (h : M.Arrived r t p d x) (f : M.Map N) (hf : f.layer.Reads r s) :
    N.Arrived s (t ^ (f.layer.e:ℕ)) p d (f.map.app x) := by
  rw [Arrived, ← Space.comp_app, f.over]
  exact Reading.Arrived.mono h f.layer hf

namespace Arrived

variable {M : Model O T} {r : Reading D O} {t : unitBall F.K}
  {p : Pilot S F} {d : D.Stone} {x : M.space F.ring}
  (h : M.Arrived r t p d x)

include h in
lemma param : M.farm.param.val x = (t : F.ring) :=
  Reading.Arrived.param h

def touch (ht : 0 < -Real.log ‖t‖) : M.farm.param.Touch where
  A := F.valEnv ht
  x := x
  hx := by
    erw [h.param]
    change t ≠ 0
    rintro rfl
    simp at ht
  norm := by
    erw [h.param]
    exact div_self ht.ne'

end Arrived

variable (M : Model O T) (r : Reading D O) (t : unitBall F.K)
  (p : Pilot S F) (d : D.Stone)

open Classical in
def measure : VDivR M.farm.param →ₗ[ℝ] ℝ :=
  if ht : 0 < -Real.log ‖t‖ then
    if h : ∃! x, M.Arrived r t p d x then
      (-Real.log ‖t‖) • (h.exists.choose_spec.touch ht).eval
    else 0
  else 0


variable {M r t p d}

lemma measure_spec (ht : 0 < -Real.log ‖t‖) (h : ∃! x, M.Arrived r t p d x)
    {x} (hx : M.Arrived r t p d x) :
    M.measure r t p d = (-Real.log ‖t‖) • (hx.touch ht).eval := by
  rw [measure,dite_eq_left ht,dite_eq_left h]
  have := h.unique hx h.exists.choose_spec
  subst x
  rfl

variable (M r t p d)

lemma measure_smul (j : R.JAll) :
    M.measure r t (j • p) d = M.measure r t p (MulOpposite.op j • d) := by
  by_cases ht : 0 < -Real.log ‖t‖
  · have h (x) : M.Arrived r t (j • p) d x ↔ M.Arrived r t p (MulOpposite.op j • d) x :=
      r.arrived_smul_iff ..
    by_cases hx : ∃! x, M.Arrived r t (j • p) d x
    · obtain ⟨x,e⟩ := hx.exists
      rw [measure_spec ht hx e,
        measure_spec ht (by simpa only [← h]) ((h x).mp e)]
      rfl
    · rw [measure,dite_eq_left ht,dite_eq_right hx,measure,dite_eq_left ht,dite_eq_right (by simpa only [← h])]
  · rw [measure,dite_eq_right ht,measure,dite_eq_right ht]

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
