module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Act
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.SceneGeo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotPay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps

/-!
# Scaled mismatch and panel toll accounts
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace AuxiliaryRecurrence

open MeasureTheory.Langlands
open _root_.MeasureTheory

section
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {Y Z : Score2 L}

lemma affine {a} (ha : 0 ≤ a) (b : ℝ) (hy : Y.InRange 0 1) (hz : Z.InRange 0 1) :
    dist ((Y.scale a).addConst b) ((Z.scale a).addConst b) ^ 2 ≤ a^2 * Y.d1 Z := by
  have y := Y.toScore.realizes_fst Z
  have z := Y.toScore.realizes_snd Z
  rw [Score2.dist_eq, Score2.toScore_addConst, Score2.toScore_addConst,
    Score2.toScore_scale, Score2.toScore_scale,
    ((y.scale ha).addConst b).d2 ((z.scale ha).addConst b),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    y.d1 z, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((y.integrable Y.l2.l1).sub (z.integrable Z.l2.l1)).abs.const_mul _)
  filter_upwards [(y.inRange_iff ..).mp hy, (z.inRange_iff ..).mp hz]
    with ⟨p,q⟩ ⟨hp,hp'⟩ ⟨hq,hq'⟩
  dsimp at *
  rw [add_sub_add_right_eq_sub, ← mul_sub, mul_pow]
  gcongr
  rw [← sq_abs]
  rw [sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma clipped (hy : Y.InRange 0 1) :
    Y ⊓ Score2.constant 1 ⊔ Score2.constant 0 = Y := by
  rw [inf_eq_left.mpr (show Y ≤ Score2.constant 1 from hy.2)]
  exact sup_eq_left.mpr hy.1

end

variable {K : Sky} {S : Static} {A B : Alphabet}
variable {L : Shape K} {F : Surface K S}

def gap (y : F.board.Flag A) (d : Shot) (X Y : Shape K) : ℝ :=
  dist ((F.left d X Y).flag ((F.reduce X).flag y))
    ((F.right d X Y).flag ((F.reduce Y).flag y))

lemma output (X : Shape K) (r) (x : (F.slot L).Cut A) :
    (F.reduce X).flag (F.out r x) = ((F.reply X x).scale (2*r)).addConst (-r) := by
  rw [Surface.reply, ← Beam.flag_scale, ← Beam.flag_addConst]
  congr 1
  exact Score2.toScore_injective (Score.addConst_eq_add ..).symm

lemma sum_gap (h : F.Sound) (hl : L.Active) (x : (F.slot L).Cut A)
    {r ε} (hr : 0 ≤ r) (hε : F.fuel x ≤ (ε : ℝ))
    {ι : Type} [Fintype ι] {D : ι → Shot} {X : Shape K} {Y : ι → Shape K}
    (hd : Shot.Star D X Y) (hx : X.Regular) (ha : L.Apart X)
    (hy : ∀ i, (Y i).Regular) (ha' : ∀ i, L.Apart (Y i)) :
    ∑ i, (D i).area X (Y i) * gap (F.out r x) (D i) X (Y i)^2 ≤
      (2*r)^2 * (2 * Surface.allowance L X ε 1) := by
  have e := h.matching hl x ε hε D X Y hd hx ha hy ha' 0 1 le_rfl le_rfl zero_le_one
  rw [sub_zero] at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [Finset.mul_sum]
  have b (U) : (F.reply U x).InRange 0 1 :=
    Beam.flag_inRange _ (h.range_resp hl x)
  apply Finset.sum_le_sum
  intro i _
  have l := (F.left (D i) X (Y i)).flag_inRange (b X)
  have r' := (F.right (D i) X (Y i)).flag_inRange (b (Y i))
  simp only [Surface.mismatch, clipped l, clipped r', gap, output,
    Beam.flag_addConst, Beam.flag_scale]
  rw [mul_left_comm ((2*r)^2)]
  exact mul_le_mul_of_nonneg_left (affine (by positivity) _ l r') (Shot.area_nonneg ..)

lemma pay_out (h : F.Sound) (hl : L.Active) (x : (F.slot L).Cut A)
    {r ε} (hr : 0 ≤ r) (hε : F.fuel x ≤ (ε : ℝ))
    {X : Shape K} (hx : X.Regular) (ha : L.Apart X) :
    (F.fee X).pay ((F.reduce X).flag (F.out r x)) ≤
      ↑(2*r * Surface.allowance L X ε 1) := by
  have pos : 0 ≤ 2*r := by positivity
  have y := (F.reply X x).toScore.realizes
  have b : ((F.reply X x).scale (2*r)).Bounded := by
    refine ⟨0, 2*r, ((y.scale pos).inRange_iff ..).mpr ?_⟩
    filter_upwards [(y.inRange_iff 0 1).mp
      (Beam.flag_inRange (F.reduce X) (h.range_resp hl x))]
      with t ⟨t0,t1⟩
    exact ⟨mul_nonneg pos t0, mul_le_of_le_one_right pos t1⟩
  rw [output, Fee.pay_addConst _ b, Fee.pay_scale _ _ pos, EReal.coe_mul]
  refine le_trans (add_le_of_nonpos_right ?_) ?_
  · exact EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hr) (Fee.total_nonneg _))
  · exact mul_le_mul_of_nonneg_left (h.pay_reply hl x ε hε X hx ha)
      (EReal.coe_nonneg.mpr pos)

lemma play {X : Screen S} (p : Fee X) {D : S.Flag A} {a b}
    (h : D.InRange a b) : p.pay (X.play D) ≤ ↑(b * p.total) := by
  rw [Fee.pay_play, EReal.coe_le_coe_iff]
  apply mul_le_mul_of_nonneg_right _ p.total_nonneg
  have k := Score.mean_monotone D.l2.l1 (Score2.constant b).l2.l1 h.2
  simpa [Static.rank_eq] using k

lemma toll_draw {g : Geo} (h : g.F.SlotLaw) {X} (hx : X.Regular)
    (hy : ∀ i, (g.C.cell X i).Regular) {a b} (hab : -a ≤ b)
    {D : g.Addr → g.S.Flag B} (hd : ∀ i, (D i).InRange (-a) b) :
    (g.F.fee X).toll a ((g.scene X).draw D) ≤
      ↑((b+a) * ((∑ i, (g.C.cell X i).energy) + X.mass * X.otherMass)) := by
  have sound := g.scene_sound h X
  refine (h.toll_le_proj (g.C.partition X) hx hy hab
    (sound.draw_inRange hd)).trans ?_
  rw [mul_add (b+a), EReal.coe_add]
  apply add_le_add_left
  rw [Finset.mul_sum,ereal_coe_sum]
  apply Finset.sum_le_sum
  intro i _
  have e : (g.F.proj (g.C.partition X) i).flag ((g.scene X).draw D) =
      (g.F.slot (g.C.cell X i)).play (D i) := sound.res_draw D i
  rw [e, Fee.toll, add_mul, ← h.fee_total (hy i), EReal.coe_add]
  exact add_le_add_left (play _ (hd i)) _

def PayAdd : Prop :=
  ∀ {S : Static} {X : Screen S} (p : Fee X) {A : Alphabet} {F G : X.Flag A},
    F.Bounded → G.Bounded → p.pay (F+G) ≤ p.pay F + p.pay G

lemma toll_adjoin (hsub : PayAdd) {X : Screen S} (p : Fee X) {Y : X.Flag A} {D : S.Flag B}
    {a b} (h : D.InRange a b) (hy : Y.Bounded) {c : ℝ} (hc : p.pay Y ≤ c) (r) :
    p.toll r (X.adjoin Y D) ≤ ↑(c + (b+r) * p.total) := by
  rw [Fee.toll, Screen.adjoin, add_mul, ← add_assoc, EReal.coe_add, EReal.coe_add]
  apply add_le_add_left
  refine (hsub p (X.run_bounded _ hy)
    (X.run_bounded _ (X.play_bounded ⟨_,_,h⟩))).trans ?_
  rw [Fee.pay_run, Fee.pay_run]
  exact add_le_add hc (play p h)

end AuxiliaryRecurrence
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
