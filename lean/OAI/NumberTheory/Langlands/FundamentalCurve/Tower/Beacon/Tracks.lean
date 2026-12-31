module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon.Roll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.SurfaceLines
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.FormPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.Smooth.DenseLines
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistLub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UISimple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Tracking a reel through a passage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped NNReal Topology
open Tint

variable {B : Base} [B.Valid] [Base.BallotAPI]
  {T : Tower B} (b : T.Beacon)
variable {I : Type} {U : UFrame I} {R : Arith}
  (p : Passage U (fun _ => B.R) R) (r : Reel U.f)

def Tracks (L : Lines T.K R) : Prop :=
  ∀ (f : Profile T.K), Continuous f → ∀ t,
    p.unit.FormPair (fun i => b.roll (r.center i) (r.window i) f t) (L.path f t)

private theorem sample (f : Profile T.K) (t : ℝ) :
    ∃ y : R.UnitForm, Continuous f →
      p.unit.FormPair (fun i => b.roll (r.center i) (r.window i) f t) y := by
  by_cases hf : Continuous f
  · have hu : UI U (fun i => (b.roll (r.center i) (r.window i) f t).rep) :=
      @UI.of_line _ _ _ p.coherent_src _ _ (.of_forall fun _ => ⟨.refl _⟩)
        ((b.tendsto_deg_roll r hf t).abs.eventually_le_const (lt_add_one _))
    simp only [hf,true_implies]
    apply p.unit.comparable_form hu (fun _ => .refl _)
    refine .of_forall fun i => ?_
    rw [← Bundle.integral_form,← Bundle.integral_form, Form.form_rep]
    rcases le_total 0 t with ht|ht
    · left; apply (Form.le_iff ..).mp
      exact (b.roll_zero _ _ f).ge.trans (b.roll_mono _ _ _ ht)
    · right; apply (Form.le_iff ..).mp
      exact b.roll_nonpos _ _ _ ht
  exact ⟨0,fun h => (hf h).elim⟩

theorem tracks_exists [SecondCountableTopology T.K] [R.FormComplete] :
    ∃ L, b.Tracks p r L := by
  choose path h using b.sample p r
  have hs : Lines.Smooth path :=
    { mono := fun {f} hf _ _ hle =>
        (h f _ hf).mono (h f _ hf) (.of_forall fun _ => b.roll_mono _ _ _ hle)
      path_zero := by
        intro f hf
        apply (h f _ hf).unique
        simp only [roll_zero]
        exact p.unit.formPair
      path_add := by
        intro f hf s t
        apply (h f _ hf).unique
        simp only [roll_add_time]
        exact (h f _ hf).add (h f _ hf)
      deg := fun hf t =>
        tendsto_nhds_unique (h _ _ hf).tendsto_deg (b.tendsto_deg_roll r hf t)
      scale := by
        intro f hf c t
        apply (h (c • f) _ (continuous_const.mul hf)).unique
        simp only [roll_smul]
        exact h f _ hf
      add := by
        intro f g hf hg t
        apply (h (f+g) _ (hf.add hg)).unique
        simp only [roll_add]
        exact (h f _ hf).add (h g _ hg)
      lub := fun {f g} hf hg =>
        (h f _ hf).lub_unit (h g _ hg) (h (f ⊓ g) _ (hf.min hg))
          (.of_forall fun _ => b.roll_lub (by norm_num)) }
  obtain ⟨L,hL⟩ := hs.extend
  refine ⟨L,fun f hf t => ?_⟩
  rw [hL f hf t]
  exact h f _ hf

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon
