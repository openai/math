module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.MatrixHeight
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Polynomial
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection

/-!
# Archimedean phases and Laurent evaluation

The phase data specifies the archimedean values of the four Laurent variables, with radii fixed by the calibration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Filter

inductive Key
| u
| t
| seed
| score
deriving DecidableEq

instance : Fintype Key where
  elems := {.u, .t, .seed, .score}
  complete k := by cases k <;> simp

/-- Normalized arch log radii given u,t log radii. -/
def Key.radii {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p) (w : Waist j.plan)
    (ru rt : ℕ → ℕ → ℝ) (n b : ℕ) : Key → ℝ
  | .u => ru n b
  | .t => rt n b
  | .seed => -w.S n
  | .score => 1

variable {p : ℕ} [Fact p.Prime]

structure ArchimedeanPhases (j : CalibrationProblem p) (f : SelectedScales j.plan) (w : Waist j.plan) where
  r : ℕ → ℕ → Key → ℝ
  seed (n b : ℕ) : r n b .seed = -w.S n
  score (n b : ℕ) : r n b .score = 1
  z : f.I → ℕ → Key → ℂˣ
  radius (i : f.I) (b : ℕ) (k : Key) :
    ‖(z i b k : ℂ)‖ = Real.exp (r (f.n i) b k)

namespace ArchimedeanPhases
variable {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
variable (s : ArchimedeanPhases j f w)

def θ (i : f.I) : Pairing.Phases :=
  fun b =>
    let z := (s.z i b .seed : ℂ)
    let r := Real.exp (-w.S (f.n i))
    (true, ⟨z / r, by
      have hr : 0 < r := Real.exp_pos _
      change z / (r : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_div,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      dsimp only [z]
      rw [s.radius, s.seed, div_self hr.ne']⟩)

lemma z_θ (i : f.I) (b : ℕ) :
    Phase.z (w.S (f.n i)) (s.θ i b) = s.z i b .seed := by
  calc
    _ = Real.exp (-w.S (f.n i)) * ((s.θ i b).2 : ℂ) := Phase.z_true _ _
    _ = _ := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

/-- Evaluation compatibility for a seed gate. -/
lemma run_poly (i : f.I) (b : ℕ) {X Y : Type}
    (A : Matrix X Y (Polynomial ℂ)) :
    Laurent.run (f.σ i () b).toAlgHom.toRingHom (s.z i b) (A.map (Laurent.poly Key.seed)) =
      MatrixHeight.run (f.σ i () b) (Phase.z (w.S (f.n i)) (s.θ i b)) A := by
  rw [s.z_θ]
  ext
  exact Laurent.eval_poly _ _ _ _

end ArchimedeanPhases

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
