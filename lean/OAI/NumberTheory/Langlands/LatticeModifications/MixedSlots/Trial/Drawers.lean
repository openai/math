module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Rectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Drawer.Envelope
import OAI.NumberTheory.Langlands.LMS.Disintegration.Rank

/-!
# Arithmetic drawers and meter

Via ordinary Pressure drawer receipt, for example: given assay soundness
and regularity at a price, the finite-array lengths compute length of an envelope
(in length semantics). Drawers for evals and means as usual.

Note: a witness deposit on an unrestricted sample, e.g. a diagonal
in constructing an envelope, need not itself be based on any fixed tier;
no eventual tier-based qualifications of representatives should be assumed
on that unrestricted sample. The relevant claim is about approximation in length
semantics by deposits on ordinary arrays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Duration EN

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

namespace Trial

variable (a : Trial w) (t : w.Tree) (τ : a.Times)

local notation "meter₀" => a.assay f t τ

open _root_.MeasureTheory

def globalDrawer : Drawer a.Pose (fun i => Room f p (a.lab R i)) where
  o _ := 0
  E := a.rect f t τ

lemma mean_total (b z i) :
    (∫ e, (meter₀).total b z i e ∂(meter₀).prob) =
      gap (a.offer f t τ b z i) 0 / a.scale f i := by
  unfold assay
  dsimp only
  rw [integral_div]
  congr 1
  simpa only [LMS.Sections.rep_zero_exact] using
    ((B.prime p).sections.avg_gap (a.offer f t τ b z i) 0).2

lemma global_records : (a.globalDrawer f t τ).Records meter₀ (fun _ => .total) :=
  fun _ _ _ => a.mean_total f t τ ..

def evalDrawer (e : a.I → (B.prime p).Eval) :
    Drawer a.Pose (fun i => (e i).system.Pt (f.lift.row 1 (a.lab R i))) where
  o _ := 0
  E i x := (B.prime p).sections.rep (a.rect f t τ i x) (e i)

variable [Complete B.R]

lemma eval_offer (b z i e) :
    a.eval f t τ b z i e =
      choosePile 0 (z i)
        (fun y => (B.prime p).sections.rep (a.rect f t τ i y) e)
        (fun y => b ⟨i, y⟩) :=
  rep_choosePile _ (B.prime p).allBounded _ (a.rect_bound f t τ i) ..

lemma eval_records (e) : (a.evalDrawer f t τ e).Records meter₀ (fun i => .eval (e i)) := by
  intro b z i
  change gap (a.eval f t τ b z i (e i)) 0 / _ = _
  rw [eval_offer]
  rfl

lemma meter : Meter meter₀ where
  prob := by change IsProbabilityMeasure (B.prime p).law; infer_instance
  total b z i := by
    apply Integrable.div_const
    simpa only [LMS.Sections.rep_zero_exact] using!
      ((B.prime p).sections.avg_gap (a.offer f t τ b z i) 0).1
  mono b z z' hz i e := by
    refine div_le_div_of_nonneg_right (gap_mono_left ?_ 0) (a.unit_pos _ _).le
    rw [eval_offer, eval_offer]
    refine pile_le.mpr ⟨le_pile .., fun y hy => ?_⟩
    exact member_le_pile _ _ (fun y => packet 0
      ((B.prime p).sections.rep (a.rect f t τ i y) e) (b ⟨i, y⟩)) (hz i hy)
  gap b c u hu z i := by
    funext e
    dsimp only [assay, Pi.sub_apply]
    rw [eval_offer, eval_offer, eval_offer, excess_mix _ _ _ _ _ hu, sub_div]
    simp_rw [Assay.mixed, max_comm (c _)]

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
