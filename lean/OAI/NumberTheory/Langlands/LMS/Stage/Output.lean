module

public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor
public import OAI.NumberTheory.Langlands.LMS.Stage.Jump.GliftJump
public import OAI.NumberTheory.Langlands.EN.Lift.Mixes
public import OAI.NumberTheory.Langlands.EN.StrongFlip

/-!
# Output of Gaussian extension

Given a Stage with Anchor, the conclusion packages a World, receiving
all centered points parallel to anchors, and a Lift of the World into a
larger Stage in a way compatible with a Jump of stages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ} {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : Stage C n} {T : Stage D n} {K : LabelKit}

def Anchor.Admit (a : S.Anchor K) (p : RefSite V) {A : Lab K}
    (x : S.sys p (a.reg.row A)) : Prop :=
  (S.sys p).Centered x ∧ a.Parallel p x

/-- The `seed` map is only relevant on centered, parallel points.
Longitude and distance preservation also determine the behavior
on translates along the anchor. -/
structure Output (j : S.Jump T) (a : S.Anchor K) where
  W : World K V
  L : Lift W T (a.reg.seq j.reg)
  isometric : L.Isometric
  mixes : L.Mixes
  law : WorldLaw W
  splitCost : SplitCost W
  split (p) : EN.Split (W.geo p)
  strongSwap (p) : StrongSwap (W.geo p)
  rate (p) (A) : (W.geo p).rate A = a.rate A
  seed (p) {A : Lab K} : S.sys p (a.reg.row A) → State (W.geo p) A
  map_seed (p) {A : Lab K} {x : S.sys p (a.reg.row A)} (hx : a.Admit p x) :
    (L.geo p).map (seed p x) = j.map p x
  seed_zero (p) (A) : seed p (0 : S.sys p (a.reg.row A)) = 0
  dist_seed (p) {A : Lab K} {x y : S.sys p (a.reg.row A)}
      (hx : a.Admit p x) (hy : a.Admit p y) :
    dist (seed p x) (seed p y) = dist x y
  lon_seed (p) {A : Lab K} {x : S.sys p (a.reg.row A)} (hx : a.Admit p x) :
    lon (seed p x) = a.lon p x
  seed_anchor (p) (A) (t) : seed p (S.sun p (a.D A t)) = anchor (W.geo p) A t
  seed_act (p) {A B : Lab K} (e : Gate A B)
      {x : S.sys p (a.reg.row A)} (hx : a.Admit p x) :
    seed p ((S.sys p).act (a.reg.iso e) x) = push e (seed p x)
  seed_mul (p) {A B : Lab K} {x : S.sys p (a.reg.row A)} {y : S.sys p (a.reg.row B)}
      (hx : a.Admit p x) (hy : a.Admit p y) :
    seed p (A := A.prod B) ((S.sys p).act (a.reg.mulIso A B) ((S.sys p).mul x y)) =
      seed p x ⊗ₑ seed p y
  seed_sun (p) {A : Lab K} {x : S.G (a.reg.row A)} (hx : a.Admit .gen x) :
    seed p (S.sun p x) = W.sunAt p (seed .gen x)
  seed_dilate (t : ℝ) {A : Lab K} {x : S.G (a.reg.row A)} (hx : a.Admit .gen x) :
    seed .gen (dilate t x) = dilate t (seed .gen x)
  height_le {A : Lab K} {x : S.G (a.reg.row A)} (hx : a.Admit .gen x) :
    W.height (seed .gen x) ≤ S.ht.h x

theorem Output.good {j : S.Jump T} {a : S.Anchor K} (O : Output j a)
    (h : ∀ p, Control (O.W.geo p)) : GoodWorld O.W where
  toWorldLaw := O.law
  toSplitCost := O.splitCost
  splitGen := O.split .gen
  splitLoc v := O.split (.loc v)
  controlGen := h .gen
  controlLoc v := h (.loc v)

end OAI.NumberTheory.Langlands.LMS.Stage
