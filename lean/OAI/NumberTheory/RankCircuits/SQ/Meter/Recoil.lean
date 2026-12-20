/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Kinetic
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Meter.Recoil

open Growth NSA Tally HX HX.Obj Arena
open scoped Classical

set_option synthInstance.maxSize 4096


variable {G : Scale}

/-- Finite ladder on a pitch. -/
structure Ladder (G : Scale) where
  h : G.R
  n : ℕˢ
  nn : 0 ≤ h
  finite : G.Mod n

namespace Ladder

variable (l : Ladder G)

instance : G.Small (HFin l.n) := G.small_hFin l.finite

def level (j : ℕˢ) := G.res (min (j : ℝˢ) l.n) * l.h
def total (f : G.R → G.R) := Scale.sum fun i : HFin l.n => f (l.level (hval i))
def cap := G.res l.n * l.h

@[legal] theorem legal_level : Legal l.level := by
  have h : Legal (fun j : ℕˢ => G.res (min (j : ℝˢ) l.n)) :=
    G.legal_res_of_mod (by legal) (fun j => by xtrop only [l.finite])
  unfold level; legal

theorem level_nn (j) : 0 ≤ l.level j := by
  unfold level
  xrtrop only [l.finite,l.nn]

theorem next (i : HFin l.n) : l.level (hval i + 1) = l.level (hval i) + l.h := by
  have le : hval i + 1 ≤ l.n := by standardize; exact i.isLt
  unfold level
  xrtrop +cash only [l.finite,le]

@[legal] theorem legal_total : Legal l.total := by unfold total; legal

theorem step (f : G.R → G.R) (hf : Legal f := by legal) :
    l.total (fun x => f (x+l.h)) - l.total f = f l.cap - f 0 := by
  have e := Legal.sum_step (f := fun j => f (l.level j)) (by legal) l.n
  rw [show l.level l.n = l.cap by rw [level,cap,min_self],
    show l.level 0 = 0 by unfold level; xrtrop +cash only [l.finite]] at e
  rw [← e]
  unfold total
  focus_sum
  intro i
  rw [l.next i]

variable {A : Arena G} {V : A.Obj} (X Y Z W : V.Pt)

/-- One-sided. -/
def toll := l.total (fun x => X.tail Y (-x)^2)

@[legal] theorem legal_toll : Legal (@toll G l A) := by unfold toll; legal

theorem nonneg : 0 ≤ l.toll X Y := by
  unfold toll total; focus_sum; intro; exact sq_nonneg _

theorem mono {X Y Z W : V.Pt} (h : X ≤ Z) (k : W ≤ Y) :
    l.toll X Y ≤ l.toll Z W := by
  unfold toll total; focus_sum
  intro
  exact pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ h k le_rfl) _

theorem sort :
    l.toll (X ⊓ Y) (Z ⊓ W) + l.toll (X ⊔ Y) (Z ⊔ W) ≤ l.toll X Z + l.toll Y W := by
  unfold toll total; focus_sum; intro; exact Pt.tail_sort ..

theorem shift (t : G.R) : l.toll X (Y.shift t) = l.toll (X.shift (-t)) Y := by
  unfold toll; congr 1; funext x
  rw [← Pt.tail_shift_shift X (Y.shift t) (-x) (-t), Pt.shift_neg_shift]

theorem drop :
    l.toll (X.shift (-l.h)) Y =
      l.toll X Y + X.tail Y (-l.cap)^2 - X.tail Y 0 ^ 2 := by
  unfold toll
  simp_rw [Pt.tail_shift,← neg_add]
  have e := l.step (fun x => X.tail Y (-x)^2)
  rw [neg_zero] at e
  linear_combination e

theorem cost :
    l.toll X Y - l.toll (X.shift (-(4*l.h))) Y ≤ 4 * X.tail Y 0 ^ 2 := by
  have e (s : G.R) (gs : 0 ≤ s) :
      l.toll (X.shift (-s)) Y - l.toll (X.shift (-(s+l.h))) Y ≤ X.tail Y 0 ^ 2 := by
    rw [neg_add, ← Pt.shift_shift, l.drop, Pt.tail_shift _ _ 0]
    have le : X.tail Y (0 + -s) ≤ X.tail Y 0 :=
      Pt.tail_mono _ _ _ _ le_rfl le_rfl (by cash)
    cash only [le]
  rw [show 4*l.h = 0+l.h+l.h+l.h+l.h by ring]
  have n := l.nn
  have e0 := e 0 le_rfl
  rw [neg_zero,Pt.shift_zero] at e0
  linear_combination e0 + e (0+l.h) (by positivity) +
    e (0+l.h+l.h) (by positivity) + e (0+l.h+l.h+l.h) (by positivity)

theorem plus {X D F : V.Pt} (d : D ≤ X) (b : D.shift (-(4*l.h)) ≤ F) :
    l.toll (D ⊔ F) Y ≤ l.toll F Y + 4 * X.tail Y 0 ^ 2 := by
  have n := l.nn
  have s := l.sort D F Y Y
  rw [inf_idem,sup_idem] at s
  have i : D.shift (-(4*l.h)) ≤ D :=
    (Pt.shift_mono (le_refl D) (show -(4*l.h) ≤ 0 by cash)).trans (Pt.shift_zero D).le
  have le : D.tail Y 0 ^ 2 ≤ X.tail Y 0 ^ 2 :=
    pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ d le_rfl le_rfl) _
  linear_combination s + l.mono (le_inf i b) (le_refl Y) + l.cost D Y + 4*le

theorem minus {X D F : V.Pt} (d : X ≤ D) (b : F ≤ D.shift (4*l.h)) :
    l.toll Y (D ⊓ F) ≤ l.toll Y F + 4 * Y.tail X 0 ^ 2 := by
  have n := l.nn
  have s := l.sort Y Y D F
  rw [inf_idem,sup_idem] at s
  have i : D ≤ D.shift (4*l.h) :=
    (Pt.shift_zero D).ge.trans (Pt.shift_mono le_rfl (by cash))
  have le : Y.tail D 0 ^ 2 ≤ Y.tail X 0 ^ 2 :=
    pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ le_rfl d le_rfl) _
  have m := l.mono (le_refl Y) (sup_le i b)
  rw [l.shift] at m
  linear_combination s + m + l.cost Y D + 4*le

theorem clamping (T : V.Pt) :
    let C := (X ⊓ T.shift (2*l.h)) ⊔ T.shift (-(2*l.h))
    l.toll C Y ≤ l.toll (T.shift (-(2*l.h))) Y + 4 * X.tail Y 0 ^ 2 ∧
    l.toll Y C ≤ l.toll Y (T.shift (2*l.h)) + 4 * Y.tail X 0 ^ 2 := by
  dsimp
  constructor
  · apply l.plus Y inf_le_left
    flat X T
    cash
  · rw [show (X ⊓ T.shift (2*l.h)) ⊔ T.shift (-(2*l.h)) =
          (X ⊔ T.shift (-(2*l.h))) ⊓ T.shift (2*l.h) by
            flat X T
            cash only [l.nn]]
    apply l.minus Y le_sup_left
    flat X T
    cash

variable {κC : HX.Sig G} {C : HX G κC} {U : C.Obj}

/-- Two-sided reserve of tail costs. -/
def penalty (R Y : U.Flag) :=
  l.toll R.unitPt Y.unitPt + l.toll Y.unitPt R.unitPt

@[legal] theorem legal_penalty : Legal (@penalty G l _ C) := by unfold penalty; legal

theorem positive (R Y : U.Flag) : 0 ≤ l.penalty R Y :=
  add_nonneg (l.nonneg ..) (l.nonneg ..)

theorem upper (R Y : U.Flag) :
    l.penalty R Y ≤ G.res l.n * R.nd Y ^ 2 := by
  have m : G.res l.n * R.nd Y ^ 2 =
           Scale.sum (fun _ : HFin l.n => R.nd Y ^ 2) := by
    have e := Scale.sum_const (I := HFin l.n) (G := G) (R.nd Y ^ 2)
    rw [hcard_hFin] at e
    exact e.symm
  rw [m]
  unfold penalty toll total
  focus_sum
  intro i
  rw [Flag.nd_sq_eq_ntail]
  exact add_le_add
    (pow_le_pow_left₀ (Pt.tail_nonneg ..)
      (Pt.tail_mono _ _ _ _ le_rfl le_rfl (neg_nonpos.mpr (l.level_nn _))) _)
    (pow_le_pow_left₀ (Pt.tail_nonneg ..)
      (Pt.tail_mono _ _ _ _ le_rfl le_rfl (neg_nonpos.mpr (l.level_nn _))) _)

/-- Recoil: clamping X around a slightly adjusted center costs a controlled
multiple of X's first term, while freeing the center's own first term. -/
theorem recoil {r : ℝˢ} (s : Span G (-r) r) (step : G.res r = 2*l.h)
    {R T Y : U.Flag} (X : U.Flag) (near : T.Nudged R (r/2))
    {a b} (ra : R.box a) (yb : Y.box b) (ma : G.Mod a) (mb : G.Mod b)
    (enough : G.res a + G.res b ≤ l.cap) :
    l.penalty (s.clamp T X) Y ≤
      l.penalty R Y - R.nd Y ^ 2 + 4 * X.nd Y ^ 2 := by
  have m : G.Mod (r/2) := by xtrop only [s.hi]
  have eq : G.res (r/2) = l.h := by xrtrop +cash only [s.hi,step]
  have up : T.unitPt ≤ R.unitPt.shift l.h := by
    rw [← eq,← Flag.unitPt_shift R m]
    exact Flag.unitPt_mono (near.le_shift m)
  have lo : R.unitPt.shift (-l.h) ≤ T.unitPt := by
    rw [← eq,← G.res_neg,← Flag.unitPt_shift R m.neg]
    exact Flag.unitPt_mono (near.symm.shift_le m)
  have u := Pt.shift_mono up (le_refl (-(2*l.h)))
  have v := Pt.shift_mono lo (le_refl (2*l.h))
  rw [Pt.shift_shift,show l.h + -(2*l.h) = -l.h by ring] at u
  rw [Pt.shift_shift,show -l.h + 2*l.h = l.h by ring] at v
  have p := l.mono u (le_refl Y.unitPt)
  have q := l.mono (le_refl Y.unitPt) v
  rw [l.drop,(ra.unitPt ma).tail_zero (yb.unitPt mb) (by cash only [enough])] at p
  rw [l.shift Y.unitPt R.unitPt,l.drop,
      (yb.unitPt mb).tail_zero (ra.unitPt ma) (by cash only [enough])] at q
  rw [Flag.nd_sq_eq_ntail,Flag.nd_sq_eq_ntail]
  unfold penalty Flag.ntail Span.clamp Span.lower Span.upper
  rw [Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,Flag.unitPt_shift,G.res_neg,step]
  obtain ⟨cp,cq⟩ := l.clamping X.unitPt Y.unitPt T.unitPt
  linear_combination p + q + cp + cq

end Ladder

end OAI.NumberTheory.RankCircuits.SQ.Meter.Recoil
