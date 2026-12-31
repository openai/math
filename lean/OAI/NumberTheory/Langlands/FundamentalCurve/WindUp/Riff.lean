module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.ExcessLow
public import OAI.NumberTheory.Langlands.ED.Scalar.VHRank
import OAI.NumberTheory.Langlands.ED.BoxBasic
import OAI.NumberTheory.Langlands.ED.Poly
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! # Mixed product identity -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace


open Renewal Width Filter Topology
variable [Division]
variable {d e : Type} [Fintype d] [Fintype e]
variable {R : Arith}
variable {s : Scalar R} {D : Set (Width d)} {E : Set (Width e)}
variable {A : Diagram d R.B} {T S : Diagram e R.B}

structure Line (s : Scalar R) (D : Set (Width d)) (A : Diagram d R.B) : Prop extends
    s.Family D A where
  zero : 0 ∈ D
  neutral : ∀ U ∈ D, (A U : R.Bundle).Neutral

/-- A tape-slot incidence. -/
structure Riff (s : Scalar R) (E : Set (Width e)) (T S : Diagram e R.B)
    (ν c : ℝ) : Prop extends Line s E T where
  rank_pos : 0 < brank (T 0)
  slot : s.Horizontal S
  epi : ∃ a, T.Natural S E a ∧
    ∀ y, (∀ i, 0 ≤ y i) →
      (R.obj.map (a (diag y))).Epic ∧ KernelBelow (R.obj.map (a (diag y))) (-ν)
  price (y) (hy : ∀ i, 0 ≤ y i) :
    bdeg (S (diag y)) = c + ν * (brank (T (diag y)) - brank (S (diag y)))

lemma Line.degree_zero (a : Line s D A) {U} (h : U ∈ D) :
    bdeg (A U) = 0 := (a.neutral _ h).deg

variable [PencilExtension.{0}]

lemma Line.tendsto (a : Line s D A) (X) (hp : X ∈ pd d) (U : Width d) (u : U.Positive) :
    Tendsto (fun q : ℚ => brank (A (X + q • U))) (𝓝[>] 0) (𝓝 (brank (A X))) := by
  have x := pd_mem a.upper a.zero hp
  have rat : Continuous (fun q : ℚ => (q : ℂ)) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.comp Rat.continuous_coe_real
  have f : Continuous (fun q : ℚ =>
      (euler brank D A (X.mat + (q : ℂ) • U.mat)).re) :=
    Complex.continuous_re.comp (a.isRank.poly.continuous.comp
      (continuous_const.add (rat.smul continuous_const)))
  have h := f.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  simp only [ContinuousWithinAt, Rat.cast_zero, zero_smul, add_zero, a.isRank.eval x,
    Complex.ofReal_re] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [← mat_smul, ← mat_add, a.isRank.eval (a.upper.add x (u.smul hq).nonneg),
    Complex.ofReal_re]

variable [R.Compatible]

lemma Line.box (a : Line s D A) (t : Line s E T)
    {X} (hx : Box s D E A T X) : Line s (joint D E) X := by
  have hf := a.toFamily.box t.toFamily hx
  refine ⟨hf,zero_mem_joint a.zero t.zero,?_⟩
  have split {W V} (w : W ∈ D) (v : V ∈ E) : Bundle.Neutral (X (W.sum V)) :=
    ((a.neutral _ w).tensor (t.neutral _ v)).of_iso (R.obj.iso (hx.splitting.iso w v))
  intro U u
  obtain ⟨_,w,_,v,p⟩ := (a.upper.mem_joint t.upper _).mp u
  obtain ⟨_,w',_,v',q⟩ := a.upper.exists_split_larger t.upper U
  exact hf.neutral_between (sum_mem_joint w v) (split w v) (split w' v') p q

variable [Division.Laws] [DeviationAPI]
variable {ν c : ℝ}

/-- Pulse identity at positive-definite widths. -/
theorem Riff.pulse (h : Riff s E T S ν c) (a : Line s D A)
    {W} (hw : W ∈ pd (d ⊕ e)) :
    bdeg (s.prod D Set.univ A S W) =
      ν * brank (s.prod D E A T W) + (c - ν * brank (S 0)) * brank (A (W.corner Sum.inl)) := by
  let X := s.prod D E A T
  let Y := s.prod D Set.univ A S
  change bdeg (Y W) = ν * brank (X W) + _
  have b := h.slot.family h.valid
  have hx : Box s D E A T X := a.isBox h.toFamily
  have hy : Box s D E A S Y :=
    (a.isBox b).mono a.upper.domain h.upper.domain Set.Subset.rfl (Set.subset_univ _)
  have x := a.box h.toLine hx
  have jW := pd_mem x.upper x.zero hw
  have rank : brank (Y W) = brank (A (W.corner Sum.inl)) * brank (S 0) :=
    a.brank_box a.zero b (a.isBox b)
      (pd_mem a.upper a.zero (Positive.corner hw Sum.inl_injective))
  suffices hW : excess X Y ν W = c * brank (A (W.corner Sum.inl)) by
    unfold excess at hW
    rw [x.degree_zero jW, rank] at hW
    linear_combination hW
  refine one_corner (f := excess X Y ν) (g := fun U => c * brank (A U)) ?_ ?_ ?_ ?_ ?_ W hw
  · have st : StepAffine (joint D E) (excess X Y ν) :=
      ((degree_affine a.effective x.upper hy.pencil).sub
        (degree_affine a.effective x.upper hx.pencil)).sub
        (step_scale ((rank_affine a.effective x.upper hx.pencil).sub
          (rank_affine a.effective x.upper hy.pencil)) ν)
    exact fun _ hw => st (pd_mem x.upper x.zero hw)
  · obtain ⟨q,nat,low⟩ := h.epi
    exact fun _ hu => excess_nonneg h.valid a.upper h.upper a.zero h.zero hx hy
      nat a.neutral low hu
  · intro U hu y yp
    have u := pd_mem a.upper a.zero hu
    have v := diag_mem h.upper.domain h.zero yp
    let ix : IsoA (X _) (A U ⊗ₒ T (diag y)) := hx.splitting.iso u v
    let iy : IsoA (Y _) (A U ⊗ₒ S (diag y)) := hy.splitting.iso u v
    unfold excess
    rw [x.degree_zero (sum_mem_joint u v), brank_iso ix, brank_iso iy, bdeg_iso iy,
      brank_tensor, brank_tensor, bdeg_tensor, a.degree_zero u, h.price _ (fun i => (yp i).le)]
    ring
  · exact step_scale (fun _ hu =>
      rank_affine a.effective a.upper a.pencil (pd_mem a.upper a.zero hu)) c
  · exact fun _ hp _ u => tendsto_const_nhds.mul (a.tendsto _ hp _ u)

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
