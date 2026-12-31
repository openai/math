module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FocusRank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FundBands
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic

/-!
# Funding the reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith} [Compatible R] {H : Axes R} {l : Lens} {δ : ℝ}
variable {p : Picker H l δ} {s : Spin}

namespace Focus
variable (F : Focus p s)

lemma ker_pays : F.Y.Pays F.ker 0 := by
  have h := p.whole.exchange ⊤ ⊥
  rw [Mor.pull_bot, top_inf_eq, Mor.push_top, p.epic.range, sup_bot_eq,
    Bundle.d_top, (F.law p.yp).neutral.deg, Bundle.d_bot, Bundle.d_top,
    (F.law p.wp).neutral.deg, EReal.coe_zero, zero_add, zero_add] at h
  simpa [Reg.Pays] using! h

lemma den_pays : F.P.Pays F.den (3*l.f) := by
  simpa only [Reg.Pays, neg_mul] using! F.good.pool

lemma jet_pays (t) : F.Y.Pays (F.jet t) (p.y*l.h) := by
  have h := (F.law p.yp).height (.ofDyad t) l.h ⟨l.pos.le, p.long⟩
  rw [Toric.Site.height_ofDyad, mul_zero, zero_add] at h
  simpa only [Reg.Pays, EReal.coe_neg, neg_neg] using! EReal.neg_le_neg_iff.mpr h

lemma patch_pays (t) : F.P.Pays (F.patch t) (l.f * 3) := by
  have h : F.d.band.Pays (F.d.x t) 3 := by simpa [Reg.Pays] using! F.good.cheap t
  rw [← F.vr]
  exact h.pad _


variable {ι : Type} [Fintype ι] [Nonempty ι] {Z : Reg R} {w : Wheel ι Z}
variable {v : R.Place} {ε : ℝ} {t : ι → Grid s}

structure Bright (w : Wheel ι Z) (v : R.Place) (t : ι → Grid s) (ε : ℝ) : Prop where
  o : w.OpenFor v s.T
  kit : TaxKit v s.T
  hi : 1 ≤ ε*s.T
  input (i : l.Row) :
    (BS.ind (w.spin (fun a => F.d.x (t a ^ Lens.step i)))).tax v s.T ≤ ε

namespace Bright
variable {F} (b : F.Bright w v t ε)
include b

lemma patch_tax (i : l.Row) (u : Grid s) :
    (BS.ind (w.spin (fun a => (⊤ : F.Y.Cut) ⊗ₓ F.patch ((t a * u) ^ Lens.step i)))).tax v s.T ≤ ε := by
  obtain ⟨e,h⟩ := F.good.slide (u ^ Lens.step i)
  simp only [patch, b.kit.spin_pad, mul_pow, ← h, b.kit.spin_turn]
  exact b.input i

lemma patch_fund (i : l.Row) (u : Grid s) :
    w.Fund v s.T (fun a => (⊤ : F.Y.Cut) ⊗ₓ F.patch ((t a * u) ^ Lens.step i))
      (7 * (p.y * l.f) * (ε*s.T)) := by
  have k := b.o.fund_tax b.kit (fun a => (F.patch_pays _).pad F.Y) (b.patch_tax i u)
  rw [Reg.rank_tensor, F.yr, F.pr] at k
  apply k.mono
  linarith only [mul_le_mul_of_nonneg_left b.hi (mul_nonneg p.yp.le l.f_pos.le)]


variable [Excess R] [v.canSpec.Good]

lemma floor_fund :
    w.Fund v s.T (fun _ => F.floorCut) (12 * (p.y * l.f) * (ε*s.T)) := by
  apply (b.o.sup (b.o.const (F.ker_pays.right F.P)) (b.o.const (F.den_pays.pad F.Y))).mono
  rw [F.yr]
  linarith only [mul_le_mul_of_nonneg_left b.hi (mul_nonneg p.yp.le l.f_pos.le)]

lemma atom_fund (i : l.Row) (u : Grid s) :
    w.Fund v s.T (fun a => F.atom i (t a) u)
      ((4*l.h+7) * (p.y * l.f) * (ε*s.T)) := by
  have h := b.o.inf (b.o.const ((F.jet_pays u.1).right F.P)) (b.patch_fund i u)
  simp only [band, ← Sb.rect_eq_tensor, IndepPair.rect_inf_rect, inf_top_eq, top_inf_eq,
    F.pr] at h
  simp only [atom, band, ← Sb.rect_eq_tensor]
  apply h.mono
  linarith only [mul_le_mul_of_nonneg_left b.hi
    (mul_nonneg (mul_nonneg p.yp.le l.f_pos.le) l.pos.le)]

end Bright
end Focus

def Picker.budget (p : Picker H l δ) :=
  l.n * p.slots * ((4*l.h+7) * (p.y * l.f)) + 12 * (p.y * l.f)


variable {ι : Type} [Fintype ι] [Nonempty ι] {Z : Reg R} {w : Wheel ι Z}
variable {v : R.Place} {ε : ℝ} {t : ι → Grid s} [Excess R] [v.canSpec.Good]

lemma Focus.Bright.fund {F : Focus p s} (b : F.Bright w v t ε)
    (S : Finset (Grid s)) (small : S.card ≤ p.slots) :
    w.Fund v s.T (fun a => F.reading (t a) S) (p.budget * (ε*s.T)) := by
  have row (i : l.Row) := b.o.finset_sup S (fun u a => F.atom i (t a) u) (b.atom_fund i)
  apply (b.o.sup (b.o.finset_inf Finset.univ _ row) b.floor_fund).mono
  simp only [Lens.Row, Finset.card_univ, Fintype.card_fin, Picker.budget]
  have h := l.pos
  have y := p.yp
  have f := l.f_pos
  have h₁ := (zero_lt_one.trans_le b.hi).le
  calc
    _ ≤ (l.n : ℝ) * (p.slots * ((4*l.h+7)*(p.y*l.f)*(ε*s.T))) +
        12 * (p.y * l.f) * (ε*s.T) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right small (by positivity)) (by positivity)) le_rfl
    _ = _ := by ring
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
