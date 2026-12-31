module

public import OAI.NumberTheory.Langlands.LatticeModifications.RowPivot.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke

/-!
# Adapters over a valuation subring on reduction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open Gauge

variable {n : ℕ} {E : Type} {A B K R : Type}
  [CommRing A] [CommRing B] [CommRing K] [CommRing R] [Algebra B R]

/-- An elementary step is specified over the larger ring. If, modulo the
step tag, the smaller ring sees a valuation ring, the source can be adapted
for the step by an element of the smaller ring with determinant one. -/
lemma adapter {s : Step n E} (f : A →+* B) (g : B →+* K)
    (tot : RowPivot.Total (g.comp f))
    {t : B} {z : Rˣ} (hg : ∀ b, g b = 0 → t ∣ b)
    (hz : algebraMap B R t = z.val)
    {x : Gauge n E R} {Y}
    (h : s.Modifies z (Coset.mk B x) Y) :
    ∃ a : Gauge n E A, (∀ e, (matrix a e).det = 1) ∧
      Coset.mk B (x * Gauge.map (algebraMap B R) (Gauge.map f a) * s.diag z) = Y := by
  obtain ⟨b,rfl⟩ := (s.modifies_mk ..).mp h
  choose u hu hc using fun e =>
    RowPivot.pivot (g.comp f) tot (matrix (Gauge.map g b) e) (s.High e)
  obtain ⟨d,hd⟩ : ∃ d : s.Edge t, Edge.src d = Gauge.map f u * b := by
    rw [Edge.exists_src_iff]
    intro i
    apply hg
    change matrix (Gauge.map g (Gauge.map f u * b)) _ _ _ = 0
    rw [map_mul,map_mul]
    exact hc _ i.1.1 i.1.2 i.2.1 i.2.2
  refine ⟨u⁻¹, fun e => ?_, ?_⟩
  · have hh := congrArg Matrix.det (congrFun (matrix_inv_mul_matrix u) e)
    have hu' : (matrix u e).det = 1 := hu e
    simpa [hu'] using hh
  · rw [← s.mk_mul_edge hz d, hd,
      mul_assoc x, ← map_mul,map_inv,inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.LatticeModifications.Step
