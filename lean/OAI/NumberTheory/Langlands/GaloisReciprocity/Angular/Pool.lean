module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.EchoMatch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam.Thin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Pooling from either working slot or fuel bank to the tower

Take lens families with good balance. Coarse beams (one per shot)
and thinness, residual estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


/-- Balanced family of shots from the band opposite the tower. -/
structure Pool (F : Surface K S) (C : Climate S) (f : Frame c K) (s : Side) (b : Band) where
  h : Setup F C f
  half : c.Half s b
  P : Finset Nat.Primes
  eps : ℝ
  spray : Shot.Spray (spray s P) K
  eps_nonneg : 0 ≤ eps
  eps_le : eps ≤ c.z (-100000000)
  balance : Balanced F (Tiles.spray s P) (f.X s b) (f.tower s)
    (b.m * (c.head s).m) eps

def Setup.pool (h : Setup F C f) (hh : c.Half s b) : Pool F C f s b :=
  Classical.choice <| by
    obtain ⟨P, ε, -, hs, he, ht, hb⟩ := h.good.spray h.big hh
    exact ⟨⟨h, hh, P, ε, hs, he, ht, hb⟩⟩

namespace Pool
variable (p : Pool F C f s b)

/-- Slots. -/
abbrev X (_p : Pool F C f s b) := f.X s b
abbrev Y (_p : Pool F C f s b) := f.tower s

/-- Denominator and weights. -/
def den (_p : Pool F C f s b) := b.m * (c.head s).m
def d := Tiles.spray s p.P
def area (i : p.P) := (p.d i).area p.X p.Y
def w (i : p.P) := p.area i / p.den

include p

lemma band : b.Good := p.half.fits.toGood
lemma star : Shot.Star p.d p.X (fun _ ↦ p.Y) where
  on i := ⟨p.spray.valid i, f.ribbon.short p.band _, f.ribbon.short (c.head_good _) _⟩
  inj := p.spray.inj

lemma den_pos : 0 < p.den := mul_pos p.band.mp (c.head_good _).mp
lemma den_floor : c.z 10000000 ≤ p.den := by
  rw [den, Tempo.mass_head]
  tropical unfold [Tempo.z] [p.half.lower, c.q_pos]

lemma slope_le : 1 + p.eps ≤ 2 := by
  have : p.eps ≤ 1 := by tropical unfold [Tempo.z] [p.eps_le, p.h.big.stock]
  linarith

lemma area_nn (i : p.P) : 0 ≤ p.area i := (p.d i).area_nonneg ..
lemma w_nn (i : p.P) : 0 ≤ p.w i := div_nonneg (p.area_nn i) p.den_pos.le

lemma rescale (g : p.P → ℝ) :
    ∑ i, p.w i * g i = (∑ i, p.area i * g i) / p.den := by
  simp [w, div_mul_eq_mul_div, Finset.sum_div]

/-- Coarse lens. -/
abbrev screen (i : p.P) := (F.lens (p.d i) p.X p.Y).screen
abbrev left (i : p.P) := F.left (p.d i) p.X p.Y
abbrev right (i : p.P) := F.right (p.d i) p.X p.Y

lemma w_rank (i : p.P) : p.w i * (p.screen i).rank = p.w i := by
  unfold w area screen
  rw [div_mul_eq_mul_div, p.h.lens.mul_lens_rank (p.star.on i)]

lemma left_bal : Beam.Balanced p.left p.w p.eps where
  nonneg := p.w_nn
  c_nonneg := add_nonneg zero_le_one p.eps_nonneg
  bound h := p.balance.left h
  δ_nonneg := p.eps_nonneg
  lower := by
    simp only [p.w_rank]
    rw [X, p.h.rank p.band _]
    exact p.balance.total

lemma total : ∑ i, p.w i ≤ 2 := by
  have h := p.left_bal.rank_le
  simp only [p.w_rank] at h
  rw [X, p.h.rank p.band _, mul_one] at h
  exact h.trans p.slope_le

lemma right_thin : Beam.Thin p.right p.w 2 :=
  Beam.Thin.mono
    ⟨p.w_nn, add_nonneg zero_le_one p.eps_nonneg, fun h => p.balance.right h⟩ p.slope_le

lemma thin :
    Beam.Thin p.left p.area (p.den * (1+p.eps)) := by
  have he : (fun i => p.den * p.w i) = p.area :=
    funext fun i ↦ mul_div_cancel₀ _ p.den_pos.ne'
  exact he ▸ p.left_bal.toThin.scale p.den_pos.le

lemma residual (A : Alphabet) :
    Beam.residual p.left p.area (p.den * (1+p.eps)) (⊤ : (F.slot p.X).Cut A) ≤
      p.den * (2*p.eps) := by
  rw [Beam.residual, mul_assoc, ← div_le_iff₀' p.den_pos, sub_div,
    mul_div_cancel_left₀ _ p.den_pos.ne', ← p.rescale]
  exact p.left_bal.residual_le _

lemma charges :
    (F.fee p.X).Charges p.left p.area :=
  p.h.lens.charges_left _ _ _ p.star (p.h.reg p.band _)

lemma mod_left (i : p.P) : (p.left i).Mod := p.h.lens.mod_left (p.star.on i)

variable {A : Alphabet} {x y : (F.slot p.X).Flag A} {a r : ℝ}

lemma defect (hx : x.InRange (-a) a) (hy : y.InRange (-r) r)
    (tx : (F.fee _).toll a x ≤ ↑(c.z 1000000))
    (ty : (F.fee _).toll r y ≤ ↑(c.z 1000000)) :
    ∑ i, p.w i *
      mist ((p.left i).flag (x+y)) ((p.left i).flag x + (p.left i).flag y) ≤
      c.z (-1000000) := by
  have ht := Fee.Charges.toll_defect (charges p) p.area_nn p.mod_left a r hx.bounded hy.bounded
  have hr : (x+y).InRange (-(a+r)) (a+r) := by rw [neg_add]; exact hx.add hy
  have e := (le_add_of_nonneg_left ((F.fee _).toll_nonneg hr)).trans
    (ht.trans (add_le_add tx ty))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at e
  rw [rescale]
  unfold mist
  tropical unfold [Tempo.z] [e, p.den_floor, p.h.big.stock]

lemma descent (ha : 0 ≤ a) (hb : a ≤ c.z 1000000)
    (hx : x.InRange (-a) a) (hy : y.InRange (-a) a)
    (tx : (F.fee _).toll a x ≤ ↑(c.z 1000000))
    (ty : (F.fee _).toll a y ≤ ↑(c.z 1000000)) :
    mist x y ≤
      (∑ i, p.w i * mist ((p.left i).flag x) ((p.left i).flag y)) +
        c.z (-1000000) := by
  have e := (Fee.Charges.d1_loss (charges p) p.thin ha hx hy).trans
    (mul_le_mul_of_nonneg_left (add_le_add tx ty) (by exact_mod_cast zero_le_two))
  rw [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff] at e
  rw [rescale]
  apply le_of_mul_le_mul_left _ p.den_pos
  rw [mul_add, mul_div_cancel₀ _ p.den_pos.ne']
  apply (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right p.den_pos.le (le_add_of_nonneg_right p.eps_nonneg))
    (mist_nonneg x y)).trans
  refine (sub_le_iff_le_add'.mp (sub_le_iff_le_add.mp e)).trans ?_
  unfold mist
  apply add_le_add_right
  tropical unfold [Tempo.z] [p.residual A, ha, hb, p.eps_le, p.den_floor, p.h.big.stock]

end Pool
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
