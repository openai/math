module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues

/-!
# Unitary gates and scaled singular value criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit Spectrum
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

lemma Tight.unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) :
    Tight w.U w.temp M :=
  .of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun i =>
    (CStarRing.norm_of_mem_unitary (U := M i) ⟨mul_eq_one_comm.mp (h i), h i⟩).le)

def unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) : A ⇝ A :=
  ⟨M, fun i => (M i)ᴴ, .tight h (fun i => mul_eq_one_comm.mp (h i))
    (.unitary _ _ h) (.unitary _ _ fun i => by simpa using mul_eq_one_comm.mp (h i))⟩

@[simp] lemma mat_unitary (A : ThermalReg w) (M : Mats A.toFrame A) (h) :
    (unitary A M h).mat = M := rfl

lemma phase_rot (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) (i : ι) :
    diagonal (f i) * (diagonal (f i))ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  change _ * starRingEnd ℂ (f i j) = 1
  rw [Complex.mul_conj', h, Complex.ofReal_one, one_pow]

abbrev phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) : A ⇝ A :=
  unitary A _ (phase_rot A f h)

@[simp] lemma mat_phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h) (i : ι) :
    (phase A f h).mat i = diagonal (f i) := rfl

/-- If normalized pitch L²-bounds are known, use log-det to check the
first (centering) condition of admissibility. -/
lemma Admissible.of_det (A : ThermalReg w) (M : Mats A.toFrame A)
    (s : ∀ i, LogSVD (M i))
    (h : Tendsto (fun i => w.temp i * Real.log ‖(M i).det‖ / Fintype.card (A i)) w.U (𝓝 0))
    (b : ∃ C : ℝ, ∀ᶠ i in w.U, 𝔼 j, (w.temp i * (s i).pitch j)^2 ≤ C) :
    Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j) :=
  ⟨h.congr (fun i => by rw [Finset.expect_eq_sum_div_card, (s i).log_det, ← Finset.mul_sum,
    Finset.card_univ]), b⟩

/-- Replace a matrix isomorphism with one using a different expression for the same matrix. -/
def remat (d : A ⇝ B) (M : Mats B.toFrame A) (h : d.mat = M) : A ⇝ B :=
  ⟨M, d.back, h ▸ d.ok⟩

section

variable (A) (M : Mats A.toFrame A) (s : ∀ i, LogSVD (M i))

def leftStave : A ⇝ A := unitary A _ (fun i => (s i).left_mul)
def rightStave : A ⇝ A := unitary A _ (fun i => (s i).right_mul)

variable (h : Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j))

include h in
lemma mat_splitStave :
    (rightStave A M s ⨟ dial A h ⨟ leftStave A M s).mat = M := by
  funext i
  rw [mat_seq, mat_seq, mat_dial, expDiag]
  simp only [mul_div_cancel_left₀ _ (w.temp_pos i).ne']
  exact (s i).eq_mul.symm

def ofStave : A ⇝ A := remat _ _ (mat_splitStave A M s h)

@[simp] lemma mat_ofStave : (ofStave A M s h).mat = M := rfl

lemma splitStave (d : A ⇝ A) (e : d.mat = M) :
    d = rightStave A M s ⨟ dial A h ⨟ leftStave A M s :=
  ext (e.trans (mat_splitStave A M s h).symm)

end
