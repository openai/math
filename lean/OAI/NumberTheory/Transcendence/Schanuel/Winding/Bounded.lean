module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.BoundedInverse
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term

/-!
# Boundedness of winding and batches

`Valid` is the condition on polynomial gates at a radius for the
center recovery estimate: bounded thermal cost of the gate and its
inverse around the circle. This will ensure pushes stay in cell
components, whether evaluated at phases or at a shift.

Also: pointwise floating implies a cross-block batch boundedSurj.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open OAI.Analysis.MatrixNorm

open Presentation Pairing Matrix Window Filter
open scoped Polynomial Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- Gate and inverse have thermal cost (fare) at most B around the circle. -/
def Valid (w : ThermalScale ι) (X : Reg ι) (r : ℝ) (g : ∀ i, PolyGate (X i)) (B : ℝ) : Prop :=
  ∀ θ : ι → Circle, BoundedSurj w X X (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B

variable {w : ThermalScale ι} {X Y : Reg ι} {r B : ℝ}

/-- Uniformize by selecting a counterexample pointwise. -/
lemma throughout {J : ι → Type*} [∀ i, Nonempty (J i)] {U : Filter ι}
    {p : ∀ i, J i → Prop} (h : ∀ s : ∀ i, J i, ∀ᶠ i in U, p i (s i)) :
    ∀ᶠ i in U, ∀ j, p i j := by
  have this (i) : ∃ j₀, p i j₀ → ∀ j, p i j := by
    by_cases g : ∀ j, p i j
    · exact ⟨Classical.ofNonempty, fun _ => g⟩
    push Not at g
    exact g.imp (fun _ hj k => (hj k).elim)
  choose s hs using this
  filter_upwards [h s] with i hi
  exact hs i hi

lemma boundedSurj_iff {M N : Mats X.toFrame X} (h : ∀ i, M i * N i = 1) :
    BoundedSurj w X X M B ↔ Fare w M B ∧ Fare w N B := by
  constructor
  · rintro ⟨-, f, N', h', f'⟩
    refine ⟨f, ?_⟩
    have : N = N' := funext fun i => left_inv_eq_right_inv
      (mul_eq_one_comm.mpr (h i)) (h' i)
    rwa [this]
  · rintro ⟨f,k⟩
    exact ⟨.refl _, f, N, h, k⟩

lemma boundedSurj_swap {M N : Mats X.toFrame X} (h : ∀ i, M i * N i = 1)
    (f : BoundedSurj w X X M B) : BoundedSurj w X X N B :=
  (boundedSurj_iff fun i => mul_eq_one_comm.mpr (h i)).mpr ((boundedSurj_iff h).mp f).symm

namespace Valid

variable {g : ∀ i, PolyGate (X i)}

lemma turn (h : Valid w X r g B) (θ : ι → Circle) :
    BoundedSurj w X X (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B := h θ

lemma iff_fare :
    Valid w X r g B ↔ ∀ θ : ι → Circle,
      Fare w (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B ∧
      Fare w (fun i => (Pairing.eval (r * (θ i : ℂ)) ((g i)⁻¹)).val) B :=
  forall_congr' fun θ => boundedSurj_iff fun i => by simp

lemma inv (h : Valid w X r g B) : Valid w X r (fun i => (g i)⁻¹) B :=
  fun θ => boundedSurj_swap (fun i => by simp) (h θ)

lemma mono {B' : ℝ} (h : Valid w X r g B) (e : B ≤ B') : Valid w X r g B' :=
  fun θ => (h θ).mono e

lemma bound (h : Valid w X r g B) {s : ℝ} (hs : B < s) :
    ∀ᶠ i in w.U, ∀ z : Circle,
      ‖(Pairing.eval (r * (z : ℂ)) (g i)).val‖ ≤ Real.exp (s / w.temp i) :=
  throughout fun θ => (h θ).fare s hs

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

omit [∀ i, NeZero (n i)] in
lemma fare_wind (h : Valid w X r g B) : Fare w (fun i => wind r (n i) (g i).val) B := by
  intro s hs
  filter_upwards [h.bound hs] with i hi
  exact wind_norm_le _ _ _ (Real.exp_pos _).le hi

omit [∀ i, NeZero (n i)] in
lemma fare_loop (h : Valid w X r g B) : Fare w (fun i => loop r (n i) (g i).val) B := by
  intro s hs
  filter_upwards [h.bound hs] with i hi
  exact loop_norm_le _ _ _ (Real.exp_pos _).le hi

lemma boundedSurj_wind (h : Valid w X r g B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X) (fun i => wind r (n i) (g i).val) B :=
  ⟨.refl _, h.fare_wind n, _, fun i => by rw [← wind_mul, Units.mul_inv, wind_one],
    h.inv.fare_wind n⟩

lemma boundedSurj_loop (h : Valid w X r g B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X) (fun i => loop r (n i) (g i).val) B :=
  ⟨.refl _, h.fare_loop n, _, fun i => by rw [← loop_mul, Units.mul_inv, loop_one],
    h.inv.fare_loop n⟩

end Valid

section Batches

private lemma exists_minimal_right {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℂ) (h : ∃ N : Matrix A B ℂ, M * N = 1) :
    ∃ N : Matrix A B ℂ, M * N = 1 ∧ ∀ N' : Matrix A B ℂ, M * N' = 1 → ‖N‖ ≤ ‖N'‖ := by
  have := FiniteDimensional.proper ℂ (Matrix A B ℂ)
  have c : IsClosed {N : Matrix A B ℂ | M * N = 1} :=
    isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const
  obtain ⟨N, hN, e⟩ := c.exists_infDist_eq_dist h 0
  refine ⟨N, hN, fun N' hN' => ?_⟩
  rw [← dist_zero_left, ← e, ← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem hN'

variable {J : Reg ι}

lemma fare_block {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    {M : ∀ i, J i → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, J i, Fare w (fun i => M i (j i)) B) :
    Fare w (fun i => rowBlockDiagonal (M i)) B := by
  intro s hs
  have all : ∀ᶠ i in w.U, ∀ j, ‖M i j‖ ≤ Real.exp (s / w.temp i) :=
    throughout fun j => h j s hs
  filter_upwards [all] with i hi
  rw [l2_norm_rowBlockDiagonal]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hi

lemma boundedSurj_block {M : ∀ i, J i → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, J i, BoundedSurj w X Y (fun i => M i (j i)) B) :
    BoundedSurj w (J.prod X) (J.prod Y) (fun i => rowBlockDiagonal (M i)) B := by
  classical
  let u : ∀ i, J i := fun i => Classical.ofNonempty
  refine ⟨(ComparableDims.refl _).prod (h u).peer, fare_block (J := J) (fun j => (h j).fare), ?_⟩
  have good (i) (j : J i) : ∃ N : Matrix (X i) (Y i) ℂ, M i j * N = 1 := by
    obtain ⟨N, hN, -⟩ := (h (Function.update u i j)).has_right
    exact ⟨N i, by simpa using hN i⟩
  choose N hN minimal using fun i j => exists_minimal_right (M i j) (good i j)
  refine ⟨(fun i => rowBlockDiagonal (N i)), fun i => ?_, fare_block (J := J) (fun j => ?_)⟩
  · rw [← rowBlockDiagonal_mul]
    simp only [hN, rowBlockDiagonal_one]
  · obtain ⟨N', hN', k⟩ := (h j).has_right
    exact k.toll.of_le fun i => minimal _ _ _ (hN' i)

lemma boundedSurj_dft (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w (rack n) (rack n) (fun i => dft (n i)) 0 :=
  .orth (.refl _) fun _ => dft_mul_conjTranspose _

lemma boundedSurj_dft_adjoint (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w (rack n) (rack n) (fun i => (dft (n i))ᴴ) 0 :=
  boundedSurj_swap (fun _ => dft_mul_conjTranspose _) (boundedSurj_dft n)

lemma boundedSurj_spin {n : ι → ℕ} [∀ i, NeZero (n i)]
    {M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, Fin (n i), BoundedSurj w X Y (fun i => M i (j i)) B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod Y) (fun i => spin (n i) (M i)) B :=
  (((boundedSurj_dft_adjoint n).kron_one X).trans
    ((boundedSurj_block (J := rack n) h).trans ((boundedSurj_dft n).kron_one Y))).mono (by simp)

end Batches

end OAI.NumberTheory.Transcendence.Schanuel.Winding
