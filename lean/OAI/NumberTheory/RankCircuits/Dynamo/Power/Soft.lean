module
public import OAI.NumberTheory.RankCircuits.Flags.Tariff
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue
public import OAI.NumberTheory.RankCircuits.Rich.Plots

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
namespace Power
set_option autoImplicit false
variable {g : Scale} {A : Arena g}
variable {V : A.Obj}

/- Two-point owe penalty. The prox can be computed exactly by moving within
an apartment (certify global optimality by integrating owe triangle). -/

variable (X Y : V.Pt) (a c : g.R)

def lower := X ⊓ (X.shift (-c) ⊔ (X.seg (Y.shift (-a)) (1/2)))
def upper := Y ⊔ (Y.shift c ⊓ (Y.seg (X.shift a) (1/2)))

def pairCost (U W : V.Pt) := c * U.owe W a + (U.d X ^ 2 + W.d Y ^ 2)/2

theorem optimal_eq (p : 0 ≤ c) :
    pairCost X Y a c (lower X Y a c) (upper X Y a c) =
      (X.tail Y a ^ 2 - X.tail Y (a-2*c)^2)/4 := by
  unfold pairCost lower upper
  flat X Y with x y

  let d := x-y+a
  let s := min c (max d 0/2)
  have hx : min x (max (x + -c)
      ((1-min (max (1/2) 0) 1)*x + min (max (1/2) 0) 1 * (y + -a))) = x-s := by cash
  have hy : max y (min (y + c)
      ((1-min (max (1/2) 0) 1)*y + min (max (1/2) 0) 1 * (x + a))) = y+s := by cash
  rw [hx,hy,show x-s-(y+s)+a = d-2*s by unfold d; ring,
    show x-y+(a-2*c) = d-2*c by unfold d; ring,
    show x-s-x = -s by ring,show y+s-y=s by ring]
  change c * max (d-2*s) 0 + ((-s)^2+s^2)/2 = (max d 0 ^ 2-max (d-2*c) 0 ^ 2)/4
  unfold s
  cash -zeta only [p]

theorem optimal (p : 0 ≤ c) (U W : V.Pt) :
    pairCost X Y a c (lower X Y a c) (upper X Y a c) ≤ pairCost X Y a c U W := by
  rw [optimal_eq _ _ _ _ p]
  unfold pairCost
  have h := Scale.mean_value_sq p (fun t =>
    (X.tail U (-t)^2 + W.tail Y (-t)^2)/2 - t*U.owe W a - X.tail Y (a-2*t)^2 / 4)
    (by legal) V.mass (by
      intro s t _ l _
      have b : X.owe Y (a-2*s) ≤ X.owe U (-s) + W.owe Y (-s) + U.owe W a := by
        rw [show a-2*s = -s+a+ -s by ring]
        linarith [X.owe_triangle U W (-s) a, X.owe_triangle W Y (-s+a) (-s)]
      linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr l), X.tail_sq_upper U (-s) (-t),
        W.tail_sq_upper Y (-s) (-t),X.tail_sq_lower Y (a-2*s) (a-2*t)])
  rw [neg_zero, mul_zero, sub_zero] at h
  cash only [h,X.tail_le_d U,W.tail_le_d Y,X.d_comm U]

private theorem gap (p : 0 ≤ c) (U W P Q : V.Pt)
    (h : ∀ U W, pairCost X Y a c P Q ≤ pairCost X Y a c U W) :
    pairCost X Y a c P Q + (P.d U^2 + Q.d W^2)/2 ≤ pairCost X Y a c U W := by
  unfold pairCost at *
  refine le_by_small ((P.d U^2 + Q.d W^2)/2) fun t l u => ?_
  apply le_of_mul_le_mul_left _ l
  linarith [mul_le_mul_of_nonneg_left (P.owe_seg Q U W a l.le u.le) p,
    P.d_seg_sq U X l.le u.le, Q.d_seg_sq W Y l.le u.le,
    h (P.seg U t) (Q.seg W t)]

theorem soft_bound (p : 0 ≤ c) (U W : V.Pt) :
    ((lower X Y a c).d U^2 + (upper X Y a c).d W^2)/2 ≤
      (U.d X ^ 2 + W.d Y ^ 2)/2 + c*(U.owe W a - X.owe Y a) + c^2*V.mass := by
  have h := gap X Y a c p U W _ _ (optimal _ _ _ _ p)
  rw [optimal_eq _ _ _ _ p] at h
  unfold pairCost at h
  linarith [X.tail_sq_upper Y a (a-2*c)]

/-- For the descent step for `owe`, one formula in two points (automorphism
image and operand; for nonnegative c). In joint scores x,y the outputs lower/upper
before mapping back move down/up respectively by
`min c ((max (x - y + a) 0)/2)`. Return a clipped midpoint. -/
def strike (z : V.Pt) (b : g.R) (i : V.Aut) (a c : g.R) :=
  ((i.symm (lower (i z) z a c)).seg (upper (i z) z a c) (1/2)).clip b

theorem strike_box (z : V.Pt) {b : g.R} (h : 0 ≤ b) (i : V.Aut) :
    (strike z b i a c).box b := Pt.clip_box _ h

@[rich] theorem rich_strike {I : NSA.Obj.{3}} {z : I → V.Pt} {b a c : I → g.R}
    {f : I → V.Aut} (h : Richly z) (k : Petit b) (l : Petit f)
    (m : Petit a) (n : Petit c) :
    Richly (fun i => strike (z i) (b i) (f i) (a i) (c i)) := by
  unfold strike lower upper; rich

private theorem midpoint (X Y Z : V.Pt) {b} (h : Z.box b) :
    ((X.seg Y (1/2)).clip b).d Z ^ 2 ≤ (X.d Z^2 + Y.d Z^2)/2 := by
  have k := (X.seg Y (1/2)).d_clip Z b
  rw [h.clip] at k
  cash [X.d_seg_sq Y Z (t:=1/2) (by cash) (by cash)]

theorem strike_bound (z y : V.Pt) {b} (h : y.box b) (i : V.Aut) (p : 0 ≤ c) :
    (strike z b i a c).d y ^ 2 ≤
      z.d y ^ 2 + c*((i y).owe y a - (i z).owe z a) + c^2*V.mass := by
  unfold strike
  apply (midpoint _ _ _ h).trans
  rw [← i.d, i.apply_symm]
  apply (soft_bound _ _ _ _ p _ _).trans_eq
  rw [i.d,y.d_comm z]; ring

end Power
end OAI.NumberTheory.RankCircuits.Arena
