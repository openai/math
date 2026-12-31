module

public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.LMS.Basic

public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Grant
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Pile
public import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
public import OAI.CategoryTheory.Langlands.ReductionTail

/-!
## Saturated offers in window vs the local LMS

Compute join costs in local LMS. Normalized rank/gap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open CategoryTheory.Langlands

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]

open FB BL

variable (A : Row (FB C)) {d : ℝ}

def cash (S : Sb (win d A.obj)) : system C A := shift (A.point (ofSb S)) d

lemma cash_sup (hd : 0 ≤ d) (S T : Sb (win d A.obj)) :
    cash A (S ⊔ T) = cash A S ⊔ cash A T := by
  simp only [cash, recover_sup hd, Row.point_sup, shift_sup]

lemma gap_cash (S : Sb (win d A.obj)) :
    gap (cash A S) 0 = A.dim⁻¹ * rk S := by
  rw [cash, gap_shift_left, ← A.point_base, ← Row.point_shift, Row.gap_point,
    gap_eq_bGap]
  exact congrArg _ ((len C).bGap_ofSb S)

lemma cash_base (hd : 0 ≤ d) (S : Sb (win d A.obj)) : 0 ≤ cash A S := by
  rw [cash, le_shift_iff, ← A.point_base, ← Row.point_shift]
  exact (A.point_le_point).mpr (le_ofSb hd S)

lemma cash_bot (hd : 0 ≤ d) :
    cash A (⊥ : Sb (win d A.obj)) = 0 := by
  refine le_antisymm (gap_eq_zero.mp ?_) (cash_base A hd _)
  rw [gap_cash, Sb.rk_bot, mul_zero]

lemma cash_tau (hd : 0 ≤ d) (S : Sb (win d A.obj)) {t : ℝ} (ht : 0 ≤ t) :
    cash A ((tau t _).push S) = shift (cash A S) (-t) ⊔ 0 := by
  rw [cash, recover_tau hd _ ht, Row.point_sup]
  change shift (A.point (shift _ _) ⊔ A.point (shift _ _)) _ = _
  rw [Row.point_shift, Row.point_shift, Row.point_base, shift_sup, cash,
    shift_shift, shift_shift, neg_add_cancel, shift_zero, shift_shift, add_comm]

lemma cash_pile {ι : Type*} (hd : 0 ≤ d) (s : Finset ι) (U : ι → Sb (win d A.obj)) :
    cash A (s.sup U) = pile 0 s (cash A ∘ U) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [pile_empty, Finset.sup_empty, cash_bot A hd]
  | @insert i s h ih =>
    rw [pile_insert _ h, Finset.sup_insert, cash_sup _ hd, ih]; rfl

variable [LengthComplete C] [GenericKit.{u}]
variable {A}

def Gate (x : system C A) (U : Sb (gen C A.obj)) : Prop :=
  Grants (A.asCell 0).val (A.asCell x).val U

namespace Gate

variable {x : system C A} {U : Sb (gen C A.obj)}

lemma chip (h : Gate x U) (hd : 0 ≤ d) :
    cash A (genRed d U) ≤ packet 0 x d := by
  rw [← Row.asCell_le, packet, Row.asCell_sup, Row.asCell_shift]
  apply le_trans _ (Grants.chip_packet h d)
  rw [cash, ← A.point_shift, Row.val_asCell_point, A.asCell_zero]
  exact le_of_eq (CForm.chip_base U hd).symm

lemma tail (h : Gate x U) (hd : 0 ≤ d) {w : ℝ} (hw : w ≤ d) :
    cash A (genTail d w U) ≤ packet 0 x w := by
  rw [genTail, cash_tau _ hd _ (sub_nonneg.mpr hw)]
  refine sup_le ((shift_mono_left _ (h.chip hd)).trans ?_) le_sup_right
  dsimp only
  rw [packet, shift_sup, shift_shift, show d + -(d - w) = w by ring]
  exact sup_le_sup_left (shift_le _ (by linarith)) _

lemma tensor {B} {y : system C B} {V}
    (h : Gate x U) (k : Gate y V) :
    Gate ((system C).mul x y) (U.tensor V) := by
  rw [Gate, ← (system C).mul_zero_zero A B, Row.val_asCell_mul, Row.val_asCell_mul]
  exact Grants.tensor h k

end Gate

/-- Tail x and ideal U with a common upper bound,
actual top atom significant and upper profile small through width d. -/
def Covers (d : ℝ) (x : system C A) (U : Sb (gen C A.obj)) (lo hi : ℝ) : Prop :=
  0 ≤ lo ∧ lo ≤ face x 0 ∧ ∃ y, Gate y U ∧ x ≤ y ∧ y ≤ 0 ∧ ceil y 0 d ≤ hi

open _root_.MeasureTheory

lemma Covers.tensor {B} {x : system C A} {y : system C B} {U V} {l m p q : ℝ}
    (conv : (system C).Convolution)
    (h : Covers d x U l p) (k : Covers d y V m q) :
    Covers d ((system C).mul x y) (U.tensor V) (l*m) (p*q) := by
  obtain ⟨hl,hx,x',hu,hxx,hx0,hp⟩ := h
  obtain ⟨hm,hy,y',hv,hyy,hy0,hq⟩ := k
  have e (x : system C A) (y : system C B) := conv 0 x 0 y
  simp only [LMS.mul_zero_zero] at e
  refine ⟨mul_nonneg hl hm,
    (mul_le_mul hx hy hm measureReal_nonneg).trans (face_tensor (e x y)),
    _, hu.tensor hv, (system C).mul_mono hxx hyy, ?_,
    (ceil_tensor hx0 hy0 (e x' y') d).trans
      (mul_le_mul hp hq measureReal_nonneg (measureReal_nonneg.trans hp))⟩
  simpa only [LMS.mul_zero_zero] using (system C).mul_mono hx0 hy0

lemma Covers.mono {x : system C A} {U} {l l' p p'}
    (h : Covers d x U l p) (h0 : 0 ≤ l') (hl : l' ≤ l) (hp : p ≤ p') :
    Covers d x U l' p' := by
  obtain ⟨-,hx,y,g,k,z,b⟩ := h
  exact ⟨h0, hl.trans hx, y, g, k, z, b.trans hp⟩

theorem invoice {ι : Type*} {s : Finset ι} (x : ι → system C A)
    (U : ι → Sb (gen C A.obj)) (w δ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hd : B ≤ d)
    (h : ∀ i ∈ s, w i ≤ B ∧ 0 ≤ δ i ∧
      ∃ l, l ≤ A.dim⁻¹ * rk (U i) ∧ ∃ W, B ≤ W ∧ Covers W (x i) (U i) l (l + δ i)) :
    |gap (choosePile 0 s x w) 0 -
      A.dim⁻¹ * rk (s.sup fun i => genTail d (w i) (U i))| ≤ (∑ i ∈ s, δ i) * B := by
  have hn := hB.trans hd
  rw [← gap_cash A, cash_pile A hn, Finset.sum_mul]
  refine pile_abs_le _ _ _ _ fun i hi => ?_
  obtain ⟨hw,δ0,l,hl,W,hW,-,hx,y,g,k,z,p⟩ := h i hi
  refine entry δ0 hB hw (hw.trans hW) k z hx p (cash_base A hn _)
    (g.tail hn (hw.trans hd)) ?_
  rw [Function.comp_apply, gap_cash, rk_genTail_of_le (hw.trans hd), mul_comm _ (rk _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (le_max_right ..)


lemma Gate.velocity [VelocityKit.{u}] (y : system C A)
    (F : Score2 (Sb (gen C A.obj))) (s : ℝ) {t : ℝ} (ht : 0 < t) (b : ℝ)
    (hy : A.asCell y = ((LForm.base A.obj).velocity F).ray 0 t) :
    Gate (clip 0 (shift y (-(s*t))) b) (F.ge s) := by
  rw [Gate, clip, Row.asCell_sup, Row.asCell_shift, Row.asCell_inf,
    Row.asCell_zero, Row.asCell_shift, hy]
  exact Grants.velocity _ _ _ ht _

open Set

omit [LengthComplete C] [GenericKit] in
lemma tail_shift (x y : system C A) (a b t : ℝ) :
    (displacement (shift x a) (shift y b)).real (Ioi t) =
      (displacement x y).real (Ioi (a + t - b)) := by
  simpa only [shift_zero, shift_shift, sub_zero, profit_shift] using
    (profit_shift (shift y b) (shift x a) 0 t).symm

/-- Paying price D (thus lattice gets shift -D at the leaf).
x actual, y straightened. -/
lemma leaf (x y : system C A) (U : Sb (gen C A.obj))
    (D b slack lo hi : ℝ)
    (hb : 0 ≤ b) (hw : d ≤ b) (hs : 0 ≤ slack)
    (gate : Gate (clip 0 (shift y (-D)) b) U)
    (hl : 0 ≤ lo) (hx : lo ≤ (displacement 0 x).real (Ioi D))
    (hy : (displacement y x).real (Ioi slack) +
      (displacement 0 y).real (Ioi (D - (d + slack))) ≤ hi) :
    Covers d (clip 0 (shift x (-D)) b) U lo hi := by
  refine ⟨hl, ?_, _ ⊔ clip 0 (shift y (-D)) b, ?_, le_sup_left,
    sup_le (clip_le _ _ hb) (clip_le _ _ hb), (ceil_clip_sup _ _ _ hw hs).trans ?_⟩
  · refine hx.trans (le_trans (le_of_eq ?_) (face_clip ..))
    simpa only [shift_zero, sub_neg_eq_add, zero_add] using (profit_shift x 0 (-D) 0).symm
  · rw [Gate, Row.asCell_sup]
    exact Grants.mono gate le_sup_right
  · rw [tail_shift, show -D + slack - -D = slack by ring]
    have e := tail_shift (0 : system C A) y 0 (-D) (-d - slack)
    rw [shift_zero, show 0 + (-d - slack) - -D = D - (d + slack) by ring] at e
    rwa [e]

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
