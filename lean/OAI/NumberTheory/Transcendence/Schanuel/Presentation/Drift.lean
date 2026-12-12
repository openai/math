module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ActionLaws
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Moments

/-!
# Exact and upper bounds for the drift
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

/-- Exact distance formula for phase-invariant states under diagonals. -/
def DiagonalLaw (X : ThermalReg w → Type*) [Wiring X] [∀ a, MetricSpace (X a)] : Prop :=
  ∀ {A : ThermalReg w} {x : X A}, PhaseInvariant x →
    ∀ {s} (h : Admissible w.U A.toFrame s),
      (∃ C : ℝ, ∀ᶠ i in w.U, 𝔼 j, (s i j)^4 ≤ C) →
      Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 (dist x (run (dial A h) x)^2))

lemma invG_dial (A : ThermalReg w) {s} (h : Admissible w.U A.toFrame s) :
    invG (A := A) (B := A) (dial A h : A ⇝ A) = dial A h.neg :=
  ext rfl

variable (X : ThermalReg w → Type*) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]

section

variable {X} {x : X A}

omit [∀ a, MetricSpace (X a)] [∀ a, Priced (X a)] in
lemma PhaseInvariant.hinges (hx : PhaseInvariant x) (sp : SpanLaw X)
    {s} (h : Admissible w.U A.toFrame s) :
    HingeLaw w.U s (ShiftedLattice.call x (run (dial A h) x)) ∧
      HingeLaw w.U (-s) (ShiftedLattice.call (run (dial A h) x) x) := by
  refine ⟨⟨hx.call_of_span sp (fun _ => LatticeAction.vol_run ..) h, h.bdd⟩, ?_⟩
  rw [← LatticeAction.call_run (invG (A := A) (B := A) (dial A h : A ⇝ A)), run_inv, invG_dial]
  exact ⟨hx.call_of_span sp (fun _ => LatticeAction.vol_run ..) h.neg, h.neg.bdd⟩

lemma PhaseInvariant.dist_sq_le_of_span (hx : PhaseInvariant x) (sp : SpanLaw X)
    {s} (h : Admissible w.U A.toFrame s)
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x (run (dial A h) x)^2 ≤ C :=
  (hx.hinges sp h).1.dist_sq_le (hx.hinges sp h).2 b

end

variable [Anchor X] [Gallery X]

lemma dialLaw : DiagonalLaw X := fun hx _ h =>
  (hx.hinges Gallery.span h).1.tendsto_dist_sq (hx.hinges Gallery.span h).2

lemma dialLaw_core [IsometricGates X] [∀ a, CAT.Space (X a)] : DiagonalLaw (CoreState X) := by
  intro A x hx s h
  have hx' : PhaseInvariant x.val := fun _ _ => congrArg CoreState.val (hx _ _)
  exact dialLaw X hx' h

variable {X}

lemma PhaseInvariant.dist_sq_le {x : X A} (hx : PhaseInvariant x) {s} (h : Admissible w.U A.toFrame s)
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x (run (dial A h) x)^2 ≤ C :=
  hx.dist_sq_le_of_span Gallery.span h b

lemma dist_base_stave (d : A ⇝ A) (M : Mats A.toFrame A)
    (s : ∀ i, Spectrum.LogSVD (M i))
    (h : Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j))
    (e : ∀ᶠ i in w.U, d.mat i = M i) :
    dist (basePt A : X A) (run d (basePt A)) = dist (basePt A : X A) (run (dial A h) (basePt A)) := by
  let : IsometricGates X := LatticeAction.rig
  rw [run_congr d (ofStave A M s h) e, splitStave A M s h _ (mat_ofStave ..),
    run_seq, run_seq]
  unfold leftStave rightStave
  rw [run_unitary_base]
  nth_rw 1 [← run_unitary_base X (fun i => (s i).left) (fun i => (s i).left_mul)]
  rw [dist_run]
