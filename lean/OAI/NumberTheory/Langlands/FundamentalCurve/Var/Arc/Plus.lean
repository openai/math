module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Green

/-!
# Seats with fresh anchors
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open scoped NNReal
namespace Arc
variable (D)

lemma free_plus (m : Machine D.P) (A : Shape) :
    D.Free (.plus m A) :=
  D.free_grow (m := m) _

variable {D}

/-- Covariance floor on a fresh extension. -/
lemma Legal.plus_cov {X} (h : D.Legal m X) (A : Shape) :
    D.L.cov (m.plus A) = M.attach (D.L.cov m) 0 (M.eye _) := by
  let x := shiftL (sndA m.A A) (.one : Loom D.P A)
  let u : (m.pair (Panel D.P A)).Iso (m.plus A) :=
    Machine.Iso.pins (((Ctx.Iso.refl _).pair
      (show x.Iso .one from ⟨.refl _, fun k => Empty.elim k⟩)).trans (.runit _))
  have g : D.L.cov (Panel D.P A) = M.eye _ := by
    erw [Meter.cov, D.L.queries_one]
    exact M.fullCov_zero
  rw [← g]
  exact (D.L.fullCov_iso u).trans (D.L.fullCov_pair h.green.pd (D.green_panel A).pd)

lemma Legal.plus_iff {X} (h : D.Legal m X) {Y} :
    D.Legal (m.plus A) Y ↔ M.PD (Y - M.attach (D.L.cov m) 0 (M.eye _)) := by
  rw [← h.plus_cov A]
  exact ⟨fun g => g.margin.diff, fun k =>
    ⟨h.spread, (D.L.base_grow (m := m) _).mpr h.margin.base, k⟩⟩

open Filter

lemma Legal.eventually_plus {X} (h : D.Legal m X) (z : M.Rect m.A.pos A.pos) :
    ∀ᶠ r : ℝ in atTop, D.Legal (m.plus A) (M.attach X z (r • M.eye _)) := by
  filter_upwards [h.margin.diff.eventually_attach z M.hermitian_eye.neg] with r hr
  rw [h.plus_iff, ← M.attach_sub, sub_zero, sub_eq_add_neg (r • _), add_comm (r • _)]
  exact hr

lemma Legal.plus_left {Y} (h : D.Legal (m.plus A) Y) :
    D.Legal m Y.toBlocks₁₁ :=
  h.restrict (.plus m A)

lemma Legal.plus_right {Y} (h : D.Legal (m.plus A) Y) :
    D.Legal (Panel D.P A) Y.toBlocks₂₂ :=
  h.restrict (.ofPanel _ (sndA ..))

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
