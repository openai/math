module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Perfect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBasic
public import OAI.NumberTheory.Langlands.AF.ShadowSum
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.LineNear

/-!
# Pairing losses
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

private theorem chi_shadow {R : Arith} (A : R.Bundle) {L : Form A.gen} (h : L ≤ A.form)
    (w : ℝ) :
    R.chi w (A.shadow L).obj = L.deg + w * R.rank A.gen := by
  rw [chi, A.deg_shadow h]
  rw [← A.rank_fiber, A.fiber_shadow h, show R.rank (⊤ : Sb A.gen).obj = R.rank A.gen from Sb.rk_top A.gen]

theorem bip_le {R : Arith} {C : Ac} (F : AF C R.B) {X Y : C}
    {L : Form (F.bundle X).gen} {M : Form (F.bundle Y).gen}
    (h : L ≤ (F.bundle X).form) (k : M ≤ (F.bundle Y).form) :
    F.bipForm L M ≤ (F.bundle (bip X Y)).form :=
  le_trans (Form.reframe_mono (Form.bip_mono h k) _) (F.bipForm_wire ..).le


variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    (A : T.Atlas) [A.Valid] (e : T.Active y)

variable {w : ℝ} (hw : 0 < w) {X Y : B.R.N}

def bipShot (p : (T.prod J).pred (A.wire hw.le ⊗ₒ X)) (q : (T.prod J).pred (A.wire hw.le ⊗ₒ Y)) :
    (T.prod J).pred (A.wire hw.le ⊗ₒ bip X Y) :=
  (T.prod J).pre (_ ◁ₐ bip.fst) p ⊓ (T.prod J).pre (_ ◁ₐ bip.snd) q

private theorem rk_bipShot (p : (T.prod J).pred (A.wire hw.le ⊗ₒ X))
    (q : (T.prod J).pred (A.wire hw.le ⊗ₒ Y)) :
    rk (bipShot A hw p q) = rk p + rk q :=
  ((T.prod J).toRankPP.pull (tLeft _)).len.prod p q

variable {A e hw} [e.Valid] [B.Valid] [T.Valid] [ActiveAPI]

theorem Perfect.bip {v} {L : Form (e.F.bundle X).gen} {M : Form (e.F.bundle Y).gen} {p q}
    (hx : Perfect A e v hw ((e.F.bundle X).shadow L) p)
    (hy : Perfect A e v hw ((e.F.bundle Y).shadow M) q)
    (h : L ≤ (e.F.bundle X).form) (k : M ≤ (e.F.bundle Y).form) :
    Perfect A e v hw ((e.F.bundle (bip X Y)).shadow (e.F.bipForm L M)) (bipShot A hw p q) where
  look := by
    rw [e.F.shadow_bipForm h k]
    exact (hx.look.pull _root_.OAI.NumberTheory.Langlands.bip.fst).inf (hy.look.pull _root_.OAI.NumberTheory.Langlands.bip.snd)
  pays := by
    rw [rk_bipShot,mul_add]
    refine le_trans ?_ (add_le_add hx.pays hy.pays)
    rw [chi_shadow _ (bip_le _ h k),chi_shadow _ h,chi_shadow _ k,
      AF.bipForm,Form.deg_reframe,Form.deg_bip]
    have r : e.R.rank (e.F.bundle (Langlands.bip X Y)).gen =
        e.R.rank (e.F.bundle X).gen + e.R.rank (e.F.bundle Y).gen :=
      (e.R.rank_iso ((e.F.toAF.seq e.R.gen).bipIso X Y)).trans (e.R.rank_bip ..)
    rw [r,mul_add,add_add_add_comm]
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
