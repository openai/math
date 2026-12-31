module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Balance
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SamplingAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Assembly
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.NumberTheory.Langlands.Score.D1Add
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.PairD1

/-! Pulse projection; charging the pooled ledger via slot addition defect. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Proj

open _root_.MeasureTheory in
lemma d1_tri {Y : Rack} {A : Alphabet} (x y z : Y.Flag A) :
    x.d1 z ≤ x.d1 y + y.d1 z := by
  simp only [Score.d1_eq_integral]
  have h₁ := Score.integrable_rdist_ge x.l2.l1 y.l2.l1
  have h₂ := Score.integrable_rdist_ge y.l2.l1 z.l2.l1
  rw [← integral_add h₁ h₂]
  exact integral_mono (Score.integrable_rdist_ge x.l2.l1 z.l2.l1) (h₁.add h₂)
    (fun _ => rdist_triangle _ _ _)

/-- Inserting an approximate first image before addition costs
at most the charge already booked. -/
lemma ledger {S : Static} {X Y : Screen S}
    {f : Fee X} {b : Beam X Y} {m : ℝ} (hm : 0 ≤ m)
    (defect : ∀ {A : Alphabet} {x z : X.Flag A}, x.Bounded → z.Bounded →
      price f b m (x + z) (b.flag x + b.flag z) ≤ f.pay x + f.pay z) :
    Ledger f b m where
  exact_price x := by simp [price, Score.d1_eq_integral]
  add x z y hx hz := by
    unfold price
    rw [add_right_comm]
    refine le_trans ?_ (add_le_add_left (defect hx hz) _)
    rw [price, add_assoc, ← EReal.coe_add, ← mul_add]
    apply add_le_add_right
    apply EReal.coe_le_coe_iff.mpr
    apply mul_le_mul_of_nonneg_left _ hm
    refine le_trans (d1_tri _ _ _) (add_le_add_right ?_ _)
    exact Score.d1_contract_add (b.flag x).l2.l1 y.l2.l1 (b.flag z).l2.l1

lemma pool_ledger {K : Sky} {S : Static} {F : Surface K S}
    {X Y : Shape K} (hf : F.LensLaw) (hx : X.Regular)
    {p : Pool F X Y} (hp : p.Valid) (star : Shot.Star p.shot X (fun _ => Y)) :
    Ledger (F.fee X) p.left (p.total / 2) := by
  apply ledger (by have := hp.pos; positivity)
  intro A x z hx' hz'
  rw [price, div_mul_eq_mul_div, hp.d1_eq]
  have add (i) := (hp.split.exact i).flag_add (p.left.flag x) (p.left.flag z)
  simp_rw [add, hp.res_left]
  exact Fee.Charges.defect (hf.charges_left _ _ _ star hx) hp.area_nonneg
    (fun i => hf.mod_left (hp.on i)) hx' hz'

lemma books : Books where
  sub := by intro _ _ p _ _ _ hf hg; exact p.pay_add_le hf hg
  ledger h hp hx := pool_ledger h.toLensLaw hx hp.toValid (hp.star (.refl _))
  -- As in Defect
  d1 {_ _ x y _} h hx hy := by
    change x.d2 y ^ 2 ≤ _
    rw [Score.d2_sq x.l2 y.l2]
    linarith only [(abs_le.mp (x.abs_pair_sub_le_d1 y h hx)).2,
      (abs_le.mp (x.abs_pair_sub_le_d1 y h hy)).1, Score.pair_comm x.toScore y.toScore]

end Proj

public theorem projection_step [PrimeBalance] [Surface.SamplingAPI] : Projection :=
  Proj.assembly Proj.books

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
