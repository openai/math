module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Dictum
public import OAI.NumberTheory.Langlands.ED.VH.RenewalVH
public import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ED.MixedChord
import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ED.WidthReal

/-! # Mixed VH with complex rows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open CategoryTheory.Langlands

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Width

variable {d e ι : Type}
variable {α : Type} [TopologicalSpace α]

lemma lcont {x : α → d → ℂ} (hx : Continuous x) :
    Continuous (fun t => leftRow (e := e) (x t)) := by
  apply continuous_pi
  rintro (i|i)
  · exact continuous_pi_iff.mp hx i
  · exact continuous_const

lemma rcont {x : α → e → ℂ} (hx : Continuous x) :
    Continuous (fun t => rightRow (d := d) (x t)) := by
  apply continuous_pi
  rintro (i|i)
  · exact continuous_const
  · exact continuous_pi_iff.mp hx i

private lemma anomaly_cont {x y : α → e → ℂ} (hx : Continuous x) (hy : Continuous y)
    {P : Matrix (d ⊕ e) (d ⊕ e) ℂ → ℂ} (h : Continuous P)
    (w z : d → ℂ) : Continuous (fun t => anomaly P w z (x t) (y t)) := by
  have X := continuous_dir (continuous_const (y := leftRow (e := e) w)) (rcont hx)
  have Y := continuous_dir (continuous_const (y := leftRow (e := e) z)) (rcont hy)
  simp only [anomaly,dxy,zero_add]
  exact (((h.comp (X.add Y)).sub (h.comp X)).sub ((h.comp Y).sub continuous_const)).neg

variable [Fintype d] [Fintype e] [Fintype ι]
variable [Division] [Division.Laws] [PencilExtension.{0}] {R : Arith} {s : Scalar R}
variable {D : Set (Width d)} {T : Diagram d R.B} {A : Diagram e R.B}
variable (hs : s.Valid)
include hs

lemma v_cont (h : s.Vertical D T) {x y : α → d → ℂ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => vgram D T (x t) (y t)) ∧
    Continuous (fun t => s.vomega D T (x t) (y t)) := by
  have a := h.family hs
  simp only [vgram,dxy,zero_add]
  refine ⟨(a.isRank.poly.continuous.comp (continuous_dir hx hy)).sub continuous_const,?_⟩
  by_cases e : Nonempty s.Anchor
  · simp only [Scalar.vomega,dite_eq_left e]
    have p := ((Classical.choice e).vertical.family hs).prod a
    exact (anomaly_cont hx hy p.isRank.poly.continuous _ _).star.div_const _
  · simp [Scalar.vomega,e,continuous_const]

lemma h_cont (h : s.Horizontal A) {x y : α → e → ℂ}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => gram A (x t) (y t)) ∧
    Continuous (fun t => s.homega A (x t) (y t)) := by
  have a := h.family hs
  simp only [gram,dxy,zero_add]
  refine ⟨((a.isDegree.poly.continuous.comp
    (continuous_dir hx hy)).sub continuous_const).div_const _,?_⟩
  by_cases f : Nonempty s.Anchor
  · simp only [Scalar.homega,dite_eq_left f]
    have p := ((Classical.choice f).vertical.family hs).prod a
    exact ((anomaly_cont hx hy p.isDegree.poly.continuous _ _).div_const _).star.div_const _
  · simp [Scalar.homega,f,continuous_const]

theorem cost_eq (t : s.Vertical D T) (a : s.Horizontal A)
    (x : ι → d → ℂ) (y : ι → e → ℂ) (W : Width (d ⊕ e)) (h : W.complex.val = off x y) :
    let X := s.prod D Set.univ T A
    IsBox s.target (tensorBi _) D Set.univ T A X ∧
      W ∈ joint D Set.univ ∧ cost s D T A x y = bdeg (X W) := by
  have z : W.corner Sum.inl = 0 := by
    apply mat_injective
    rw [mat_zero]
    ext i j
    change W.complex.val (.inl i) (.inl j) = 0
    rw [h]
    simp [off,Matrix.sum_apply,dir_apply]
  have w := t.upper.joint_right_univ (e := e) (X := W)
  have hw := w.mpr (by rw [z]; exact t.zero)
  refine ⟨(t.family hs).isBox (a.family hs), hw, ?_⟩
  rw [cost, ← h]
  exact ((t.family hs).prod (a.family hs)).isDegree.eval hw

theorem mixed [R.Compatible] [VH]
    (t : s.Vertical D T) (pos : 0 < brank (T 0)) (a : s.Horizontal A)
    (x : ι → d → ℂ) (y : ι → e → ℂ) :
    cost s D T A x y =
      ((brank (T 0) * bdeg (A 0) - brank (A 0) * ∑ i, ∑ j,
        (vgram D T (x i) (x j) * star (gram A (y i) (y j)) +
          s.vomega D T (x i) (x j) * star (s.homega A (y i) (y j))).re : ℝ) : ℂ) := by
  have dense (k : Type) : DenseRange (fun z : ι → k → GaussRat =>
      fun i => GaussRat.toComplex ∘ z i) :=
    DenseRange.piMap (fun _ => GaussRat.denseRange_row)
  revert x y
  rw [← Prod.forall']
  intro p
  refine ((dense d).prodMap (dense e)).induction_on p (isClosed_eq ?_ ?_) ?_
  · apply ((t.family hs).prod (a.family hs)).isDegree.poly.continuous.comp
    exact continuous_finsetSum _ fun i _ =>
      (continuous_dir (rcont (by fun_prop)) (lcont (by fun_prop))).add
        (continuous_dir (lcont (by fun_prop)) (rcont (by fun_prop)))
  · refine Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul
      (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ => ?_))))
    refine Complex.continuous_re.comp (((v_cont hs t ?_ ?_).1.mul
      (h_cont hs a ?_ ?_).1.star).add ((v_cont hs t ?_ ?_).2.mul (h_cont hs a ?_ ?_).2.star))
    all_goals fun_prop
  · rintro ⟨x,y⟩
    dsimp only [Prod.map]
    rw [(cost_eq hs t a _ _ (rack x y) ?_).2.2, rack, VH.degree hs t a pos]
    change (rack x y).mat = _
    rw [rack_mat, off]
    exact Finset.sum_congr rfl (fun i _ => add_comm ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
