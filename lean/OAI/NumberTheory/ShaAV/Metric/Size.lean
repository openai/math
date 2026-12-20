module
public import OAI.NumberTheory.ShaAV.Metric.Sup
public import OAI.NumberTheory.ShaAV.PV.Basic

/-!
# Size, peaks, and chordal distance

The chordal function uses the sup norm, not the Euclidean norm. We won't
need it to be a metric in the archimedean case.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*}

/-- Sup norm of Plücker coordinates of a pair. -/
def wedge (x y : ι → ℂ) : ℝ :=
  w.sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1)

end OAI.NumberTheory.RankCircuits.EC.World

namespace SAV.PV

variable (X : PV)

/-- Maximum norm of normalized coordinates. -/
def size (w : World) (x : X) : ℝ := w.sup (X.coord x)

/-- Maximum attained at coordinate `i`. -/
def Peak (w : World) (x : X) (i : X.ι) : Prop :=
  w.v (X.coord x i) = X.size w x

/-- Sup-norm chordal distance. -/
def chord (w : World) (x y : X) : ℝ :=
  w.wedge (X.coord x) (X.coord y) / (X.size w x * X.size w y)

lemma le_size (w : World) (x : X) (i : X.ι) : w.v (X.coord x i) ≤ X.size w x :=
  w.le_sup (X.coord x) i

@[mist_rule rhs]
lemma one_le_size (w : World) (x : X) : 1 ≤ X.size w x := by
  obtain ⟨i, hi, _⟩ := X.normalized x
  simpa [hi] using X.le_size w x i


lemma size_pos (w : World) (x : X) : 0 < X.size w x :=
  zero_lt_one.trans_le (X.one_le_size w x)

lemma exists_peak (w : World) (x : X) : ∃ i, X.Peak w x i :=
  have : Nonempty X.ι := ⟨X.lead x⟩
  w.exists_eq_sup (X.coord x)

@[mist_rule]
lemma le_size' (w : World) (x : X) (i : X.ι) :
    w.v (X.coord x i) ≤ X.size w x ∧
    (w.v (X.coord x i) = X.size w x ↔ X.Peak w x i) :=
  ⟨X.le_size w x i, Iff.rfl⟩

variable {X} {w : World} {x : X} {i : X.ι}

lemma Peak.eq (h : X.Peak w x i) : w.v (X.coord x i) = X.size w x := h

lemma Peak.ne (h : X.Peak w x i) : X.coord x i ≠ 0 := by mist +canonProp only [h.eq]

end SAV.PV
