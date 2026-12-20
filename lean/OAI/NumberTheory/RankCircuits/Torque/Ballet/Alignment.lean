/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Duet
public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Pack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


/-- Cone test. The upper bound on the squared distance from X + rW
to Y obtained from pairwise data should vanish at standard part.
No requirement that such additions associate. -/
@[trop_unfold] def Aligned (X Y : V.Flag) (r : ℝ) (W : V.Flag) : Prop :=
  (X.nd Y)^2 +
    G.ofReal r * (2*(W.npair X - W.npair Y) + G.ofReal r * W.npair W) ≤ₐ[2] 0

namespace Aligned

variable {X Y W U : V.Flag} {r : ℝ}

/-- The test preserves alignment when replacing the gate by an
arbitrary one with matching pair change and smaller norm. -/
lemma replace (a : Aligned X Y r W)
    (d : U.npair X - U.npair Y =ₐ[2] W.npair X - W.npair Y)
    (n : U.npair U ≤ₐ[2] W.npair W) : Aligned X Y r U := by
  have d' := d.mul_left (show G.ofReal r ≼ 1 by trop)
  have n' : G.ofReal r ^ 2 * (U.npair U - W.npair W) ≤ₐ[2] 0 := by xtrop only [n]
  trop +ring only [a,d',n']

lemma span (a : Aligned X Y r W) (nn : 0 ≤ r) : Span (X + W.scale (std r)) Y 0 := by
  apply Span.of_tiny
  trop only [a,lift_sq X Y W nn]

lemma duet (p : Play d q ε V) (hv : Wide V) (j)
    {F J Q : Bin → V.Flag} (a : ∀ i, Aligned (F i) (J i) r (Q i)) :
    Aligned (p.duet j F) (p.duet j J) r (p.duet j Q) := by
  rw [Aligned,p.duet_nd_sq _ _ _ hv]
  simp only [p.duet_pair _ _ _ hv]
  trop +ring only [a .main,a .store]


open Arena

private lemma hit (x w : V.unitView.Pt) (c : G.R) (nn : 0 ≤ c) :
    let y := x + c • w
    x.d y ^ 2 + c * (2*(w.pair x - w.pair y) + c * w.pair w) = 0 := by
  dsimp
  rw [Pt.d_sq_pair]
  flat x w

  rw [max_eq_left nn]; ring

/-- Packed transitions known on scalar lanes pass the test. -/
lemma pack {f g h} (x : Shows p z X f) (y : Shows p z Y g) (w : Shows p z W h)
    (nn : 0 ≤ r) (eq : ∀ l, f l + G.ofReal r • h l = g l) :
    Aligned X Y r W := by
  refine ((x.sq y).add ((((w.pair x).sub (w.pair y)).mul 2 |>.add
    ((w.pair w).mul (G.ofReal r))).mul (G.ofReal r))).bound ?_
  intro l
  rw [← eq l, hit _ _ _ (by xrtrop +cash)]
  exact .refl _

end Aligned
