module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Vertex
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
import OAI.NumberTheory.Transcendence.Geo.Gauge.Coords

/-! # Gauges as solutions -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Module Matrix
open scoped TensorProduct Kronecker

namespace OAI.NumberTheory.Transcendence
open Cell GaugeVertex

variable {K : Type} [Field K] {s : K →+* ℂ}

def Gauge.solution (g : Gauge s) (v : GaugeVertex s) : GL v.n ℂ :=
  g.gl v.X v.i v.b

variable [HBFinite]

lemma Gauge.holds (g : Gauge s) :
    (gaugeDiagram s).Holds (algebraMap ℚ ℂ) g.solution := by
  constructor
  · intro _ h
    exact h.elim
  · rintro v w _ ⟨t, h, φ, rfl⟩
    let b := finBasis ℚ ((w.X.shift t).HB (Sp.pt s) ℚ v.i)
    have e : (v.arrowMatrix w h φ).map (algebraMap ℚ ℂ) =
        shiftMat s h b w.b * pullMat s φ v.b b :=
      LinearMap.toMatrixOver_comp _ v.b b w.b _ _
    rw [e, solution, solution, val_gl, val_gl, Matrix.mul_assoc,
      g.toBaseGauge.pull_matrix, ← Matrix.mul_assoc, ← g.toBaseGauge.shift_matrix,
      Matrix.mul_assoc]
  · rintro v w u _ ⟨h, φ, rfl⟩
    let b := finBasis ℚ ((v.X ⊗ w.X).HB (Sp.pt s) ℚ u.i)
    have e : (v.pairMatrix w u h φ).map (algebraMap ℚ ℂ) =
        pullMat s φ b u.b * crossMat s h v.b w.b b :=
      LinearMap.toMatrixOver_comp _ (v.b.tensorProduct w.b) b u.b _ _
    rw [e, solution, solution, solution, val_gl, val_gl, val_gl,
      Matrix.mul_assoc, g.toBaseGauge.cross_matrix,
      ← Matrix.mul_assoc, ← g.toBaseGauge.pull_matrix, Matrix.mul_assoc]

open Groups

lemma gaugeDiagram_holds_iff (a : ∀ v : GaugeVertex s, GL v.n ℂ) :
    (gaugeDiagram s).Holds (algebraMap ℚ ℂ) a ↔ ∃ g : Gauge s, g.solution = a := by
  refine ⟨fun h => ?_, ?_⟩
  · let c : Gauge.Coords s := {
      Frame := fun X i m => X.BBasis s i m
      exists_frame := fun X i => ⟨⟨_⟩, ⟨finBasis ℚ _⟩⟩
      b := id
      mat := fun x => a ⟨_, _, x⟩
      pull := fun f x y => (h.arr (arrow_pull x y f)).symm
      shift := fun e x y => (h.arr (arrow_shift e x y)).symm
      cross := fun e x y z => (h.pair (pair_cross e x y z)).symm
    }
    exact ⟨c.gauge, funext fun v =>
      c.gl_gauge (X := v.X) (i := v.i) (m := ⟨v.n⟩) v.b⟩
  · rintro ⟨g, rfl⟩
    exact g.holds

end OAI.NumberTheory.Transcendence
