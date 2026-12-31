module

public import OAI.NumberTheory.Langlands.Reel.Phase
public import OAI.NumberTheory.Langlands.Reel.Tint
public import OAI.NumberTheory.Langlands.ReelRoll
public import OAI.Analysis.Langlands.Age.Camera
public import OAI.Analysis.Langlands.Age.Tile

/-!
# Energy budget for gridded age profiles

Interface for calibration. Use a pair of cameras (coarse and fine). Resolution
at most `exp(2k)`. Boundary budget via `Camera.Clear.layers`. Axis cells can
use the same camera API with the axis probability measure.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.Reel

open _root_.MeasureTheory TimeGroup Age Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (S : Roll K) {D : Hub} {ι : Type}

/-- Scene coordinates. -/
abbrev SceneIx (n : ι → ℕ) := Option ((Σ i, Fin (n i) × Fin (n i)) × Bool)

variable {n : ι → ℕ} (τ : ∀ i, C.Tint D (n i)) (k : ℕ)

/-- Coordinates: pitch and real (`false`) and imaginary (`true`) parts of tint
matrix entries on inverse label. -/
def scene (z : TimeGroup (C.G k)) : SceneIx n → ℝ
  | none => z.1.toAdd
  | some (⟨i, a, b⟩, false) => ((τ i).T (C.blur k z).2⁻¹ a b).re
  | some (⟨i, a, b⟩, true) => ((τ i).T (C.blur k z).2⁻¹ a b).im

/-- Field of view. -/
def frame : Measure (TimeGroup (C.G k)) :=
  (kappa (C.G k)).restrict {z | |z.1.toAdd| ≤ k}

abbrev Lens := Camera (TimeGroup (C.G k))

/-- Relative-leg grid. -/
structure Grid where
  coarse : C.Lens k
  fine : C.Lens k

namespace Grid

variable {C k} (g : C.Grid k)

abbrev Code := C.A k × Fin g.coarse.n × Fin g.fine.n

/-- Cell identifier. -/
def code (z : TimeGroup (C.G k)) : g.Code :=
  ⟨C.record k z, g.coarse.snap z, g.fine.snap z⟩

end Grid

variable [Fintype ι]

/-- Resolution + boundary budget for any law. -/
abbrev Focus (L : C.Lens k) (μ : Measure (TimeGroup (C.G k))) (R : ℝ) : Prop :=
  L.Clear (C.scene τ k) μ (2 * (k+1)) R

/-- Resolution + boundary budget for relative-leg law. -/
def Reliable (L : C.Lens k) : Prop :=
  ∃ R ∈ Icc 1 (Real.exp (2*k)), C.Focus τ k L (C.frame k) R

namespace Grid

variable {C k} (g : C.Grid k)

def Ready (g : C.Grid k) (τ : ∀ i, C.Tint D (n i)) : Prop :=
  C.Reliable τ k g.coarse ∧ C.Reliable τ k g.fine

/-- Cells are tiles within the field of view. -/
def Tiles : Prop :=
  ∀ a b : ℝ, -(k:ℝ) ≤ a → b ≤ k → ∀ s : Set g.Code,
    Tile {z | z.1.toAdd ∈ Ioc a b ∧ g.code z ∈ s}

/-- The calibration grid estimate at scale L with constant U. `c` is the
**signal** exponential rate; use 1/2 for constant age, -1/2 for constant
thickness. -/
def Estimate (g : C.Grid k) (S : Roll K) (L U : ℝ) : Prop :=
  ∀ a b c : ℝ, -(k:ℝ) ≤ a → b ≤ k → b - a ≤ L → |c| ≤ 1 →
    ∀ {j : Type} [Fintype j] (f : j → Age (C.G k)) (w : j → g.Code → ℝ) (T : ℝ),
      (∀ i z, f i z = w i (g.code z) * box c a b z) →
      (∀ z, ∑ i, |(f i).sig z| ≤ T) →
        ∑ i, ‖(C.score S k).vec (f i)‖ ^ 2 ≤ U * (1+k) * T^2

end Grid

/-- The grid budget throughout C. -/
structure Budget : Prop where
  tiles {D : Hub} {ι : Type} [Fintype ι] {n : ι → ℕ} (τ : ∀ i, C.Tint D (n i)) :
    (∀ i, (τ i).Arch) → ∀ k (g : C.Grid k), g.Ready τ → g.Tiles
  estimate {D : Hub} {ι : Type} [Fintype ι] {n : ι → ℕ} (τ : ∀ i, C.Tint D (n i)) :
    (∀ i, (τ i).Arch) → ∀ L, ∃ U, 0 < U ∧
      ∀ k (g : C.Grid k), g.Ready τ → g.Estimate S L U

end OAI.NumberTheory.Langlands.Reel

namespace OAI.NumberTheory.Langlands.Reel

open _root_.MeasureTheory TimeGroup Age Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (S : Roll K) {D : Hub} {ι : Type} {n : ι → ℕ}
  (τ : ∀ i, C.Tint D (n i)) (k : ℕ)

theorem frame_univ : C.frame k univ = ENNReal.ofReal (2 * k) := by
  rw [frame, Measure.restrict_apply_univ]
  simp_rw [abs_le]
  refine (Age.pitch_preserving.measure_preimage (s := Icc (-(k:ℝ)) k) measurableSet_Icc.nullMeasurableSet).trans ?_
  rw [Real.volume_Icc]
  congr 1
  ring

instance : IsFiniteMeasure (C.frame k) :=
  ⟨by rw [frame_univ]; exact ENNReal.ofReal_lt_top⟩

variable {C τ k}

theorem continuous_scene (h : ∀ i, (τ i).Arch) : Continuous (C.scene τ k) := by
  have hT := fun i => (h i).continuous
  apply continuous_pi
  rintro (_|⟨⟨i, a, b⟩, (_|_)⟩) <;> simp only [scene]
  · fun_prop
  · exact Complex.continuous_re.comp (((hT i).comp (C.blur k).continuous.snd.inv).matrix_elem a b)
  · exact Complex.continuous_im.comp (((hT i).comp (C.blur k).continuous.snd.inv).matrix_elem a b)

theorem scene_le (h : ∀ i, (τ i).Arch) {z : TimeGroup (C.G k)}
    (hz : |z.1.toAdd| ≤ 2 * (k+1)) (i : SceneIx n) :
    |C.scene τ k z i| ≤ 2 * (k+1) := by
  have hb : (1 : ℝ) ≤ 2 * (k+1) := by linarith
  rcases i with (_|⟨⟨i, a, b⟩, (_|_)⟩)
  · exact hz
  · exact (Complex.abs_re_le_norm _).trans (((h i).norm_entry _ a b).trans hb)
  · exact (Complex.abs_im_le_norm _).trans (((h i).norm_entry _ a b).trans hb)

variable (k) [Fintype ι]

theorem exists_focus (h : ∀ i, (τ i).Arch) {R : ℝ} (hR : 1 ≤ R)
    {μ : Measure (TimeGroup (C.G k))} [IsFiniteMeasure μ]
    (hm : μ.real univ ≤ 2 * (k+1)) :
    ∃ L, C.Focus τ k L μ R :=
  Camera.exists_clear (continuous_scene h).measurable (by linarith) hm hR

theorem exists_focus_frame (h : ∀ i, (τ i).Arch) {R : ℝ} (hR : 1 ≤ R) :
    ∃ L, C.Focus τ k L (C.frame k) R := by
  refine exists_focus k h hR ?_
  rw [Measure.real, frame_univ, ENNReal.toReal_ofReal (by positivity)]
  linarith

theorem exists_ready (h : ∀ i, (τ i).Arch) {r R : ℝ}
    (hr : r ∈ Icc 1 (Real.exp (2*k))) (hR : R ∈ Icc 1 (Real.exp (2*k))) :
    ∃ g : C.Grid k, g.Ready τ ∧
      C.Focus τ k g.coarse (C.frame k) r ∧ C.Focus τ k g.fine (C.frame k) R := by
  obtain ⟨a, ha⟩ := exists_focus_frame k h hr.1
  obtain ⟨b, hb⟩ := exists_focus_frame k h hR.1
  exact ⟨⟨a,b⟩, ⟨⟨r,hr,ha⟩, ⟨R,hR,hb⟩⟩, ha,hb⟩
end OAI.NumberTheory.Langlands.Reel
