module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Triangle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage

namespace Resolution

variable {r : Resolution} {K : Type} [Field K] {Ω : Type}

/-- Output slope bins. -/
abbrev Pair (r : Resolution) := r.out.I × r.out.I

lemma pair_size : Fintype.card r.Pair ≤ exp (2*10^10*r.p) := by
  rw [Fintype.card_prod]; lcash [r.out_size]

namespace Triangle

/-- Barycentric fractions compatible with both output labels. -/
structure Compatible (t : r.Triangle) (b : r.Pair) (v : Trio ℝ) : Prop extends Interior v where
  left : |v.avg t.left.s - r.out.label b.1| ≤ 4*r.eta
  right : |v.avg t.right.s - r.out.label b.2| ≤ 4*r.eta

variable {t : r.Triangle} {b : r.Pair} {u v : Trio ℝ}

private lemma cramer (s t : Trio ℝ) (e : u.total = v.total) :
    (u 0 - v 0) * det s t =
      (u.avg s - v.avg s) * (t 1 - t 2) - (u.avg t - v.avg t) * (s 1 - s 2)
    ∧ (u 1 - v 1) * det s t =
      (u.avg t - v.avg t) * (s 0 - s 2) - (u.avg s - v.avg s) * (t 0 - t 2) := by
  have h : u 2 = v.total - u 0 - u 1 := by cash unfold [Trio.total]
  simp only [Trio.avg,h,Trio.total,det]
  constructor <;> cash only

private lemma det_small {x D a b s t : ℝ}
    (eq : x*D = a*t - b*s) (sep : r.gap^2 ≤ |D|)
    (ha : |a| ≤ 8*r.eta) (hb : |b| ≤ 8*r.eta)
    (hs : |s| ≤ 6*r.radius) (ht : |t| ≤ 6*r.radius) :
    |x| ≤ exp (-r.p)/2 := by
  have small : 2*(8*r.eta)*(6*r.radius) ≤ exp (-r.p)/2 * r.gap^2 := by
    lcash [r.big] unfold [eta,radius,gap]
  rw [← mul_le_mul_iff_of_pos_right (by cash [r.gap_pos] : 0 < |D|), ← abs_mul, eq]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  cash [exp_pos (-r.p)]

/-- Once output labels are specified, the triangle determines
contributing fractions to high accuracy. -/
lemma Compatible.close (hu : t.Compatible b u) (hv : t.Compatible b v) :
    ∀ j, |u j - v j| ≤ exp (-r.p) := by
  have e := hu.total.trans hv.total.symm
  obtain ⟨p,q⟩ := cramer t.left.s t.right.s e
  have hs : |u.avg t.left.s - v.avg t.left.s| ≤ 8*r.eta := by
    cash only [hu.left,hv.left]
  have ht : |u.avg t.right.s - v.avg t.right.s| ≤ 8*r.eta := by
    cash only [hu.right,hv.right]
  have bd {a} (c : r.Stencil a) i : |c.s i - c.s 2| ≤ 6*r.radius := by
    cash only [c.bound i,c.bound 2]
  have h0 := det_small p t.sep hs ht (bd _ _) (bd _ _)
  have h1 := det_small q t.sep ht hs (bd _ _) (bd _ _)
  apply three <;> cash only [h0,h1,e] unfold [Trio.total]

lemma anchor (t : r.Triangle) (b : r.Pair) :
    ∃ v, Interior v ∧ ∀ u, t.Compatible b u → ∀ j, |u j - v j| ≤ exp (-r.p) := by
  by_cases h : ∃ v, t.Compatible b v
  · obtain ⟨v,hv⟩ := h
    exact ⟨v,hv.toInterior,fun _ hu => hu.close hv⟩
  · exact ⟨fun _ => 1/3, ⟨fun _ => by cash, fun _ => by cash,
      by cash unfold [Trio.total]⟩,fun _ hu => (h ⟨_,hu⟩).elim⟩

end Triangle

namespace Stencil

/-! ### Barycenters as output slope labels -/

variable {axis : Axis}

lemma avg_bound (c : r.Stencil axis) {v} (hv : Interior v) :
    |v.avg c.s| ≤ 3*r.radius := by
  cash [c.bound 0,c.bound 1,c.bound 2,hv.nonneg 0,hv.nonneg 1,hv.nonneg 2,
    hv.total] unfold [Trio.total,Trio.avg]

variable {w : Watch K Ω} {X : Trio (Ω → K)} {c : r.Stencil axis}
    (n : ℕ) (p : w.R.Point)

/-- On a single triple of input slices with the indicated fractions. -/
lemma Near.mark (h : c.Near (2*r.eta) w X)
    (hl : c.l.axis ≠ spindle)
    {i : Trio w.R.I} {v} (hv : Interior v)
    (hi : ∀ j, w.R.At (i j) (v j * p.r)) :
    w.R.Mark c.l ((v.avg c.s - 2*r.eta)*p.r) (tri n p (diced i (w.triple X))) ∧
    w.R.Mark (-c.l) ((-v.avg c.s - 2*r.eta)*p.r) (tri n p (diced i (w.triple X))) := by
  have pos j := mul_nonneg (hv.nonneg j) p.pos.le
  constructor
  · let d : Trio ℝ := fun j => (c.s j - 2*r.eta)*(v j*p.r)
    have e : (v.avg c.s - 2*r.eta)*p.r = d.total := by
      cash [hv.total,r.eta*p.r] unfold [d,Trio.avg,Trio.total]
    rw [e]
    exact tri.mark n p hl (fun j => (h j).lo.slice (w.root _) (hi j) (pos j))
  · let d : Trio ℝ := fun j => -(c.s j + 2*r.eta)*(v j*p.r)
    have e : (-v.avg c.s - 2*r.eta)*p.r = d.total := by
      cash [hv.total,r.eta*p.r] unfold [d,Trio.avg,Trio.total]
    rw [e]
    exact tri.mark n p (l := -c.l) hl (fun j => (h j).hi.slice (w.root _) (hi j) (pos j))

def output (c : r.Stencil axis) (k : r.out.I) :=
  Cuts.box c.l (r.out.label k) (r.out.right k)

lemma Near.label (h : c.Near (2*r.eta) w X) (hl : c.l.axis ≠ spindle)
    {i : Trio w.R.I} {v} (hv : Interior v)
    (hi : ∀ j, w.R.At (i j) (v j * p.r)) {k}
    (hne : (c.output k).act _ (tri n p (diced i (w.triple X))) ≠ 0) :
    |v.avg c.s - r.out.label k| ≤ 4*r.eta := by
  obtain ⟨lo,up⟩ := h.mark n p hl hv hi
  have rt := tri.rate n p (diced i (w.triple X))
  have e : r.out.right k = r.out.label k + r.eta := rfl
  have pr := p.pos
  have sm := r.eta_pos
  rw [abs_le]
  constructor <;> by_contra! bad <;> apply hne
  · rw [output,Cuts.act,box_def,e,rt.high_zero up (by cash),
      rt.high_zero up (by cash),sub_self]
  · rw [output,Cuts.act,box_def,e,rt.high_eq lo (by cash),
      rt.high_eq lo (by cash),sub_self]

lemma Near.cover (h : c.Near (2*r.eta) w X) (hl : c.l.axis ≠ spindle) :
    ∑ k, (c.output k).act _ (w.tri n p X) = w.tri n p X := by
  have both i :
      w.R.Mark c.l (-r.out.rad*p.r) (tri n p (diced i (w.triple X))) ∧
      w.R.Mark (-c.l) (-r.out.rad*p.r) (tri n p (diced i (w.triple X))) := by
    by_cases zero : tri n p (diced i (w.triple X)) = 0
    · rw [zero]; exact ⟨Port.zero _,Port.zero _⟩
    obtain ⟨v,hv,hi⟩ := tri.shape n p (X := w.triple X) (fun j => w.pos _) zero
    obtain ⟨lo,up⟩ := h.mark n p hl hv hi
    refine ⟨lo.lower ?_,up.lower ?_⟩
    all_goals cash [c.avg_bound hv,p.pos,show r.out.rad = 8*r.radius from rfl,
      r.eta_small,r.gap_le,r.radius_big]
  have t := tri.triple n p (w.triple X)
  exact Mesh.cover _ p.pos (tri.rate n p (w.triple X))
    (l := c.l) (t.port fun i => (both i).1) (t.port fun i => (both i).2)

end Stencil

namespace Triangle

variable {t : r.Triangle} {w : Watch K Ω} {X : Trio (Ω → K)}
    (n : ℕ) (p : w.R.Point)

def post (t : r.Triangle) (b : r.Pair) :=
  (t.left.output b.1).thenDo (t.right.output b.2)

lemma post_length (t : r.Triangle) (b) : (t.post b).length = 2 := rfl

lemma Fits.sum (h : t.Fits w X) :
    ∑ b, (t.post b).act _ (w.tri n p X) = w.tri n p X := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [post,Cuts.act,LinearMap.comp_apply, ← map_sum,
    h.1.cover n p t.left_axis, h.2.cover n p t.right_axis]

/-- Simplex constraint for a contributing triple of slices after
applying the two output boxes. -/
lemma Fits.compatible (h : t.Fits w X)
    {b : r.Pair} {i : Trio w.R.I}
    (hne : (t.post b).act _ (tri n p (diced i (w.triple X))) ≠ 0) :
    ∃ v, t.Compatible b v ∧ ∀ j, w.R.At (i j) (v j * p.r) := by
  obtain ⟨v,hv,hi⟩ := tri.shape n p (X := w.triple X) (i := i)
    (fun _ => w.pos _) (fun e => hne (by rw [e,map_zero]))
  rw [post,Cuts.act,LinearMap.comp_apply] at hne
  refine ⟨v,⟨hv, h.1.label n p t.left_axis hv hi ?_,
    h.2.label n p t.right_axis hv hi ?_⟩,hi⟩
  · exact fun e => hne (by rw [e,map_zero])
  · have over : (t.right.output b.2).Over t.right.l.axis := rfl
    have e : Function.Commute ((t.left.output b.1).act w.R) ((t.right.output b.2).act w.R) :=
      over.comm_box t.diff _ _
    exact fun z => hne (by rw [← e _,z,map_zero])

end Triangle
end Resolution
end OAI.NumberTheory.RankCircuits.Sharp
