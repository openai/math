module

public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.NumberTheory.Langlands.LMSProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadDeficit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.BT.Product.ProductReader
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.PrismRead
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PureState
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor

/-!
# Arithmetic local products and specialization

Applications of mixed-rectangle reading, compatible with ordinary
specialization at an aggregate place or an evaluation thereof. The
passive specialization distributes evenly with respect to the active
window, which allows reading *arbitrary* active profiles depending
on passive slopes, even after taking their lattice combinations.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

/-! ## Evenness under aggregation

Only dense disintegration needed.
-/

namespace LMS.SectionsInputs

variable {C : Ac} [Tensor C] [Rows C]
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : LMS C} {L : Ω → LMS C}
  {R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop}
  (h : SectionsInputs S μ L R)
  {A B : Row C}

include h

private lemma gap_weighted {x y : S A} {f g} (hx : R A x f) (hy : R A y g) :
    gap (Weight.mk (c := A.dimPos) x) ⟨y⟩ =
      ∫ i, gap (Weight.mk (c := A.dimPos) (f i)) ⟨g i⟩ ∂μ := by
  simp_rw [Weight.gap_eq_mul, gap]
  rw [integral_const_mul, integral_sub ((h.continuous_rk hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((h.continuous_rk (h.inf hx hy)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), h.integral_rk hx, h.integral_rk (h.inf hx hy)]

open BTMetric

/-- Dense disintegration compatible with passive prism transfers
evenness in each sample to the aggregate, at *any* active basepoint. -/
theorem even
    {D : Type*} [CompleteLattice D] [Ranked D]
    {y : Weight B.dimPos (S B)} {g : ∀ i, Weight B.dimPos (L i B)}
    (Q : Prism D y) (q : ∀ i, Prism D (g i))
    (hy : R _ y.val (fun i => (g i).val))
    (hr : ∀ w b, R _ (Q.rect w b).val.val.val
      (fun i => ((q i).rect w b).val.val.val))
    (he : ∀ i a, ((L i).product A B).Even a (q i))
    (x : Weight A.dimPos (S A)) :
    (S.product A B).Even x Q := by
  apply (BT.Product.even_iff ..).mpr
  intro w b u hu hu'
  let W : S A → Weight A.dimPos (S A) := Weight.mk
  let V : S (A * B) → Weight (A * B).dimPos (S (A * B)) := Weight.mk
  let v := (Q.rect w b).val.val.val
  let clip (a : S A × S A) := a.1 ⊔ a.2 ⊓ shift a.1 w
  suffices ∀ a : S A × S A,
      gap (V (S.mul a.1 v)) (V (S.mul (clip a) y.val)) =
        gap (W (shift a.1 w)) (W (clip a)) * rk b by
    let p := (x.val,u.val)
    have ec : clip p = u.val := by
      change x.val ⊔ u.val ⊓ (shift x w).val = _
      rw [inf_eq_left.mpr (Weight.val_le.mpr hu'), sup_eq_right.mpr (Weight.val_le.mpr hu)]
    have := this p
    rw [ec] at this
    exact this.trans (by change gap (shift x w) u * _ = _; rw [gap, inf_eq_right.mpr hu'])

  intro a
  let := topologicalLattice (S A)
  have cW : Continuous W := Weight.uniformContinuous_mk.continuous
  have cV : Continuous V := Weight.uniformContinuous_mk.continuous
  have cs : Continuous (fun a : S A × S A => shift a.1 w) :=
    continuous_shift.comp (continuous_fst.prodMk continuous_const)
  have cc : Continuous clip := continuous_fst.sup (continuous_snd.inf cs)
  refine ((h.dense A).prod (h.dense A)).denseRange_val.induction_on a (isClosed_eq ?_ ?_) ?_
  · exact BTMetric.continuous_gap.comp
      ((cV.comp ((S.continuous_mul ..).comp (continuous_fst.prodMk continuous_const))).prodMk
       (cV.comp ((S.continuous_mul ..).comp (cc.prodMk continuous_const))))
  · exact (BTMetric.continuous_gap.comp ((cW.comp cs).prodMk (cW.comp cc))).mul_const _
  rintro ⟨⟨a,c⟩,⟨f,ha⟩, ⟨k,hk⟩⟩
  dsimp only

  have hv := hr w b
  have hs := h.shift ha w
  have hc := h.sup ha (h.inf hk hs)
  unfold V W clip
  rw [h.gap_weighted (h.mul ha hv) (h.mul hc hy),
    h.gap_weighted hs hc, ← integral_mul_const]
  apply integral_congr_ae
  refine .of_forall fun i => ?_
  let x' : Weight A.dimPos _ := ⟨f i⟩
  let u' : Weight A.dimPos _ := ⟨f i ⊔ k i ⊓ shift (f i) w⟩
  have lo : x' ≤ u' := (Weight.val_le.mp le_sup_left)
  have hi : u' ≤ shift x' w :=
    Weight.val_le.mp (sup_le (le_shift _ w.property.le) inf_le_right)
  change _ = gap (shift x' w) u' * _
  conv_rhs => rw [gap, inf_eq_right.mpr hi]
  exact (BT.Product.even_iff ..).mp (he i x') w b u' lo hi

end LMS.SectionsInputs

namespace ArithmeticIntersections.Arith

variable {R : Arith} {v : R.Place}

namespace Specialization

variable (s : Specialization v) [s.Good]

private theorem strip_left (A B : R.Bundle) (w : PosReal) (u : A.Cut) :
    s.strip 0 w (A.tensor B) ((Sb.pair ..).left u) = (s.strip 0 w A u).tensor 0 := by
  simpa only [Sb.tensor_top, Sb.pair_left, add_zero, Place.Lat.scalarLat_eq, shift_zero] using
    (s.strip_tensor_scalar 0 w 0 A B u).symm

private theorem strip_right (A B : R.Bundle) (w : PosReal) (u : B.Cut) :
    s.strip 0 w (A.tensor B) ((Sb.pair ..).right u) = Place.Lat.tensor 0 (s.strip 0 w B u) := by
  simpa only [Sb.top_tensor, Sb.pair_right, add_zero, Place.Lat.scalarLat_eq, shift_zero] using
    (s.scalar_tensor_strip 0 w 0 A B u).symm

private theorem compatible_of_even
    [LengthComplete R.G]
    (S : LMS R.B)
    (pt : {A : Row R.B} → v.Lat A.bdl → S A)
    (Q : (A : Row R.B) → Prism A.bdl.Cut (0 : Weight A.dimPos (S A)))
    (rect : ∀ A w u, ((Q A).rect w u).val.val.val = pt (s.strip 0 w _ u))
    (mul_pt : ∀ {A B : Row R.B} (a : v.Lat A.bdl) (b : v.Lat B.bdl), S.mul (pt a) (pt b) = pt (a.tensor b))
    (zero : ∀ A : Row R.B, pt (0 : v.Lat A.bdl) = 0)
    (A B) (he : (S.product A B).Even 0 (Q B)) :
    (S.product A B).Compatible (Sb.pair ..) (Q A) (Q B) (Q (A * B)) where
  even := he
  origin := S.product_mul_zero ..
  left w u := Weight.ext <| by
    change _ = S.mul _ 0
    rw [rect, rect, ← zero B, mul_pt]
    exact congrArg (@pt (A * B)) (s.strip_left ..)
  right w u := Weight.ext <| by
    change _ = S.mul 0 _
    rw [rect, rect, ← zero A, mul_pt]
    exact congrArg (@pt (A * B)) (s.strip_right ..)

end Specialization

/-- Shared hypothesis for mixed reading; obtain from
`EvalConvolution.of_extreme`. -/
class EvalConvolution : Prop where
  conv {R : Arith} {v : R.Place} [LMS.RevalueAPI.{0}] (e : v.Eval) :
    e.system.Convolution

theorem EvalConvolution.of_extreme [EvalExtreme] [LMS.DichotomyAPI.{0}]
    (H : LMS.ConvolutionAPI.{0}) : EvalConvolution where
  conv e := (H _).mpr e.pure

variable [LMS.RevalueAPI.{0}] [EvalConvolution]

/-- Evaluation local product has displacement convolution. Thus it satisfies
evenness against *arbitrary* passive prisms. -/
theorem Place.Eval.convolves (e : v.Eval) (A B : Row R.B) :
    (e.system.product A B).Convolves :=
  e.system.convolves (EvalConvolution.conv e)

namespace Specialization

variable [LengthComplete R.G] [EvalRank] (s : Specialization v) [s.Good]

theorem compatible_prismEval (e : v.Eval) (A B : Row R.B) :
    (e.system.product A B).Compatible (Sb.pair ..) (s.prismEval e A)
      (s.prismEval e B) (s.prismEval e (A * B)) :=
  s.compatible_of_even _ (fun x => e.pt x) _ (s.rect_prismEval e)
    (fun _ _ => e.mul_pt ..) (fun _ => e.pt_zero)
    _ _ ((e.convolves A B).even _ _)

variable [LMS.CompletionTheory.{0}]

/-- Aggregate evenness against passive ordinary strips, any active
basepoint. -/
theorem even_prismSystem (A B : Row R.B) (x : v.Total A) :
    (v.system.product A B).Even x (s.prismSystem B) := by
  refine v.sectionsInputs.even (g := fun _ => 0) _ (fun e => s.prismEval e B)
    (v.sectionsInputs.zero B) (fun w u => ?_) (fun e a => (e.convolves A B).even _ _) x
  exact ⟨s.strip 0 w B.bdl u, rfl, rfl⟩

theorem compatible_prismSystem (A B : Row R.B) :
    (v.system.product A B).Compatible (Sb.pair ..) (s.prismSystem A)
      (s.prismSystem B) (s.prismSystem (A * B)) :=
  s.compatible_of_even _ (fun x => x.pt) _ (s.rect_prismSystem)
    (fun _ _ => Place.Lat.mul_pt ..) (fun _ => Place.Lat.pt_zero) _ _ (s.even_prismSystem A B _)

end Specialization
end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

variable {R : Arith} [R.Coherent] {v : R.Place}
  {s : Specialization v} {len : R.C → ℝ}

/-- Thus to read deficits on clear grids, supply the corresponding
solar rows on the aggregate or evaluated system:
`h` respectively from `compatible_prismSystem` or
`compatible_prismEval`. -/
theorem canRead_of_compatible
    {S : LMS R.B}
    {Q : (A : Row R.B) → Prism A.bdl.Cut (0 : Weight A.dimPos (S A))}
    (h : ∀ A B, (S.product A B).Compatible (Sb.pair ..) (Q A) (Q B) (Q (A * B)))
    (hm : ∀ A, s.PrismModel len _ (Q A))
    (hc : ∀ {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] (B : Row R.B)
      {G : Grid Ω B.bdl.Cut}, B.bdl.Neutral → B.bdl.ClearGrid G → (Q B).Carries G) :
    s.CanRead len := by
  intro Ω _ _ X Y G _ hy px py hg
  let A := X.row px
  let B := Y.row py
  change s.ReadDeficit len A.bdl B.bdl G
  have := BTMetric.rankCC (Weight A.dimPos (S A))
  have := BTMetric.rankCC (Weight B.dimPos (S B))
  have := BTMetric.rankCC (Weight (A * B).dimPos (S (A * B)))
  refine readDeficit_of_prism (hm A) (hm (A * B)) fun d =>
    ⟨(S.product A B).room (h A B).origin (h A B).even (hc B hy hg) d, rfl, ?_⟩
  intro a t _
  exact BTWin.le_def.mpr ((h A B).rect d a (G.cut t)).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
