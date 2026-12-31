module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Stage.Depth
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.Tower.TiltFn
public import OAI.ArithmeticGeometry.Langlands.Cyclo

/-!
# Test run with a cyclotomic motion

The motion depth is at least j−m−O(1). Matched edges have a genuine
Galois action to high precision. At terminals χ−1 is deep (depth ≥j);
at center it is shallower by m.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "F" => Tilt p (Cp p)
local notation "ε" => Subtype.val (Tilt.eps p)

open Adic

variable (p) in
structure Scene (s : Stage) (J : ℕ) where
  drift : Drift p
  trial : drift.Trial
  denom : trial.denom = s.denom p
  contact : trial.contact = s.contact
  dc : trial.dc = 0
  dt : trial.dt = 0
  iso (x a) : ‖drift.y x a‖ = ‖a‖
  analytic (a) : drift.T.TiltFn (fun x => drift.y x a)
  small (x) : Deep p (drift.y x ε - ε) ((p : ℝ)^(J*s.m-(s.m+1)))
  shallow : Depth p (cycloQ ℚ_[p] p trial.gc - 1) (((J : ℝ)-1)*s.m)
  deep (x) : Deep p (cycloQ ℚ_[p] p (trial.gt x) - 1) ((J : ℝ)*s.m)

namespace Scene

variable {s : Stage} {J : ℕ} (R : Scene p s J)

/-- Contact and common lower bound at either end. -/
def Good (x : R.drift.T.X) (g : Gp p) : Prop :=
  SharpClose (R.drift.y x) g s.contact ∧ Deep p (cycloQ ℚ_[p] p g - 1) (((J : ℝ)-1)*s.m)

theorem good_center : R.Good R.trial.c R.trial.gc := by
  refine ⟨?_, R.shallow.deep⟩
  simpa only [R.contact, R.dc, Drift.twist_zero] using R.trial.match_c.close

theorem good_terminal (x : R.trial.U) : R.Good x (R.trial.gt x) := by
  refine ⟨?_, (R.deep x).mono (by gcongr; linarith)⟩
  simpa only [R.contact, R.dt, Drift.twist_zero] using (R.trial.match_t x).close

end Scene

open Filter

class SceneAPI : Prop where
  exists_scene (p : ℕ) [Fact p.Prime] (J : ℕ) (hJ : 2 ≤ J) :
    ∀ᶠ m in atTop, ∀ s : Stage, s.m = m → Nonempty (Scene p s J)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
