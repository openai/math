module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
import OAI.NumberTheory.Langlands.BenchNear
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Euler.Degree

/-!
# Vertical price slice and probe polynomial
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
open Lab Podium

variable {z w : ℂ} {D : ℕ}

lemma pos_tube (hz : 0 < z.im) (hw : 0 < w.im) :
    pos z w ∈ (orthant Bool).tube := by
  refine orthant_tube.mpr ?_
  rintro (_|_)
  · exact hw
  · exact hz

/-- An aperture slice gives an initial polynomial price. -/
lemma slice {V : Venue (orthant Bool)} (b : V.P.Bench D) (hz : 0 < z.im) :
    ∃ F, Price.PolyOn (fun w => V.P.price (pos z w)) Price.uhp F D ∧
      Price.Initial (fun w => V.P.price (pos z w)) D := by
  let y : Bool → ℝ := fun i => if i then 0 else 1
  have hx : pos z 0 ∈ (orthant Bool).ctube :=
    orthant_ctube.mpr (by rintro (_|_) <;> simp [pos,hz.le])
  have hy : (orthant Bool).NN y := orthant_nn.mpr (by rintro (_|_) <;> simp [y])
  have hp : (orthant Bool).Pos (im (pos z 0) + y) :=
    orthant_pos.mpr (by rintro (_|_) <;> simp [pos,y,hz])
  have e (w : ℂ) : pos z 0 + w • rc y = pos z w := by
    funext i
    cases i <;> simp [pos,y]
  exact ⟨_, by simpa only [e] using b.slice_poly hx hy hp,
    by simpa only [e] using b.slice_initial hx hy hp⟩

variable {ι : Type} {L : Lab ι}

/-- Polynomial probing charge before deferral, centered at the
vertical price and varying by multiples of its height. -/
def probe (W : Venue L) (p : Route Bool ι) (z w : ℂ) (X : W.C.Obj) : Polynomial ℂ :=
  Euler.line (-(p (pos z w))) (rc ((-w.im) • vert p)) (W.P.χ X)

variable {W : Venue L} {p : Route Bool ι}

lemma degree_probe (b : W.P.Bench D) (z w : ℂ) (X : W.C.Obj) :
    (probe W p z w X).natDegree ≤ D :=
  (Euler.natDegree_line_le ..).trans (b.degree _)

lemma probe_eval (b : W.P.Bench D) (safe : p.Safe (orthant Bool) L)
    (hz : 0 < z.im) (hw : 0 < w.im) (X : W.C.Obj) (t : ℝ) :
    (probe W p z w X).eval (t:ℂ) = (W.P.fare (p (pos z (w + w.im*t))) X).Z := by
  have h := pos_tube hz (w := w + w.im*t) (by simpa)
  rw [probe, Euler.eval_line,
    b.fare_Z (safe.maps_closed ((orthant Bool).tube_subset_ctube h))]
  refine congrArg (MvPolynomial.eval · (W.P.χ X)) ?_
  let y : Bool → ℝ := fun i => if i then 0 else 1
  have e : pos z (w + w.im*t) = pos z w + ((t:ℂ) • rc (w.im • y)) := by
    funext i
    cases i <;> simp [pos,y,mul_comm]
  rw [e,p.move,map_smul p.lin,p.real,map_smul p.vec,neg_add,neg_smul,map_neg,smul_neg]
  rfl

/-- Probe coefficient bound before deferral. -/
def Cheap (W : Venue L) (p : Route Bool ι) (d : ℕ) (A : ℝ) : Prop :=
  ∀ z w : ℂ, 0 < z.im → 0 < w.im → w.im ≤ z.im / 2 →
    ∀ (X : W.C.Obj) (k : ℕ), d < k →
      ‖(probe W p z w X).coeff k‖ ≤
        A * (w.im / z.im) * (W.P.fare (p (pos z w)) X).m

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
