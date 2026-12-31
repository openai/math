module

public import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-! # Floorplan of original widths -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ED
open scoped InnerProductSpace

open Width

variable {d : Type}

/-- Stable by all diagonal moves. -/
structure Floorplan (D : Set (Width d)) : Prop where
  zero : 0 ∈ D
  diag_add (W) : W ∈ D → ∀ x, W + diag x ∈ D

/-- Real (rational symmetric) widths. -/
def plain : Set (Width d) := {W | ∀ i j, (W.complex.val i j).im = 0}

lemma plain_floorplan : Floorplan (plain (d := d)) where
  zero := by intro i j; simp
  diag_add W h x := by
    classical
    intro i j
    have : (W + diag x).complex.val = W.complex.val + (diag x).complex.val := by
      rw [complex_add]; rfl
    rw [this, complex_diag_val, Matrix.add_apply, Complex.add_im, h, Matrix.diagonal_apply]
    split <;> simp

variable [Fintype d]

lemma score_plain {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : (d → ℂ) →ₗ[ℂ] E) {W : Width d} (h : W ∈ plain) :
    score v W = ∑ i, ∑ j, (W.complex.val i j).re *
      (⟪v (Pi.basisFun ℂ d i), v (Pi.basisFun ℂ d j)⟫_ℂ).re := by
  classical
  change ∀ i j, (W.complex.val i j).im = 0 at h
  simp only [score, scoreC_apply, Complex.re_sum, Complex.mul_re, h, zero_mul, sub_zero, Pi.basisFun_apply]

namespace Floorplan

variable {D : Set (Width d)} (h : Floorplan D)
include h

omit [Fintype d] in
lemma domain : IsDomain D :=
  ⟨⟨_,h.zero⟩, fun _ hw x _ => h.diag_add _ hw x⟩

lemma sub_one [DecidableEq d] {W} (w : W ∈ D) (q : ℚ) : W - q • (1 : Width d) ∈ D := by
  have a := h.diag_add _ w ((-q) • 1)
  rwa [diag_smul, diag_one, neg_smul, ← sub_eq_add_neg] at a

lemma completed_all : completed D = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro W
  obtain ⟨q,hq⟩ := (positive_one.eventually_smul_sub (-W)).exists
  exact Or.inr ⟨_, h.sub_one h.zero q, by simpa [add_comm] using hq⟩

lemma region {U} (hu : Upper U) (ne : (D ∩ U).Nonempty) :
    IsDomain (D ∩ U) ∧ Upper (completed (D ∩ U)) := by
  classical
  refine ⟨⟨ne, fun _ hw x hx =>
    ⟨h.diag_add _ hw.1 x,hu.domain.add_diag hw.2 x hx⟩⟩, Upper.of_down ne ?_⟩
  rintro W ⟨w,u⟩
  obtain ⟨V,v,pos⟩ := hu.down u
  obtain ⟨q,qp,k⟩ := pos.exists_sub_smul (1 : Width d)
  refine ⟨_,⟨h.sub_one w q, hu.up v ?_⟩, by simpa using positive_one.smul qp⟩
  rw [sub_right_comm]
  exact k.nonneg

lemma effective_region {w r} (hr : IsScore r) (ne : (D ∩ effective r w).Nonempty) :
    IsDomain (D ∩ effective r w) ∧ Upper (completed (D ∩ effective r w)) :=
  h.region (hr.upper ⟨_,ne.some_mem.2⟩) ne

end Floorplan
end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
