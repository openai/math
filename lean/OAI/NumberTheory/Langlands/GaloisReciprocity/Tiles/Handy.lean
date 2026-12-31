module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Feed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayClip
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect

/-! Handy flags: closure properties. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

lemma retoll {S : Static} {X : Screen S} {A : Alphabet} (p : Fee X)
    {R T : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T) {x : X.Flag A} (r : x.InRange (-R) R) :
    p.toll T (x.clip (-T) T) ≤ p.toll R x + (T : EReal) * p.total := by
  rcases le_total T R with h|h
  · exact (p.toll_clip_symm_le r ht h).trans (le_add_of_nonneg_right (mul_nonneg
      (EReal.coe_nonneg.mpr ht) (EReal.coe_nonneg.mpr p.total_nonneg)))
  · rw [show x.clip (-T) T = x from
          Score2.toScore_injective (r.mono (neg_le_neg h) h).clip_eq]
    rw [Fee.toll, EReal.coe_mul]
    exact add_le_add (le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (mul_nonneg hr p.total_nonneg))) le_rfl

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
variable {A B : ∀ [Tick], Alphabet} {x y : ∀ [Tick], (L.slot s b).Flag A}

lemma Handy.of_approx (hw : Often L.Works) (hb : Bench L s b)
    (m : Mild x) (e : Hazy x y)
    {R : ∀ [Tick], ℝ} (p : 0 ≤ glim R) (r : Often (y.InRange (-R) R))
    (fee : Costs rate (b.vol s) ((L.fee s b).toll R y)) : Handy x := by
  have c : Costs rate (b.vol s) ((cap : EReal) * (L.fee s b).total) :=
    (hb.total hw).of_mul (r := cap) (by rw [glim_cap]; exact moderate_self)
      wide_cap.pos.le (by pulse; rfl)
  refine ⟨m,m.tame,_, (m.clip wide_cap).trans (e.clip ..),?_,fee.of_add c ?_⟩
  · unfold Fits; pulse; exact Score.inRange_clip _ (by linarith [cap_ge])
  · pulse [r,p] with a hp; exact retoll _ hp (by linarith [cap_ge]) a

lemma Handy.add (hx : Handy x) (hy : Handy y)
    (hw : Often L.Works) (hb : Bench L s b) : Handy (x+y) := by
  obtain ⟨u,e,r,c⟩ := hx.cheap.serves
  obtain ⟨v,f,t,d⟩ := hy.cheap.serves
  unfold Fits at r t
  refine of_approx hw hb (hx.toMild.add hy.toMild) (e.plus f) (R := cap+cap) ?_ ?_ (c.of_add d ?_)
  · pulse; linarith [cap_ge]
  · pulse [r,t] with a b; exact (a.add b).mono (by linarith) le_rfl
  · pulse [r,t] with a b; exact Fee.toll_add_le _ _ _ ⟨_,_,a⟩ ⟨_,_,b⟩

lemma Handy.scale (hx : Handy x) (hw : Often L.Works) (hb : Bench L s b)
    {c : ∀ [Tick], ℝ} (hc : 0 ≤ glim c) (m : Moderate base (glim c)) :
    Handy (x.scale c) := by
  obtain ⟨u,e,r,p⟩ := hx.cheap.serves
  unfold Fits at r
  refine of_approx hw hb (hx.toMild.scale hc m) (e.scale hc m) (R := c*cap) ?_ ?_
    (p.of_mul (between.subpower.moderate.trans m) hc ?_)
  · pulse [hc] with g; exact mul_nonneg g (by linarith [cap_ge])
  · pulse [r,hc] with a g; exact (a.scale g).mono (by linarith) le_rfl
  · pulse [hc] with g; exact (Fee.toll_scale _ _ _ g).le

lemma Handy.run (hx : Handy x) (p : ∀ [Tick], Port A B) :
    Handy ((L.slot s b).run p x) :=
  ⟨hx.toMild.run p,hx.cheap.run p⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
