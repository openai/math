/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Marker.Orbit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Sync

open Arena NSA Growth ScaleSeq

variable {A : Arena topS} {V : A.Obj}

structure Reference (P : Play V) (k : ℕˢ) (R : V.Pt) : Prop where
  retirement : RetireOK k
  legal : Legal (fun s => P s)
  steady : Steady P k R
  bound : ∀ x, ScoreOK k outer x → lap P R R x ≼ₐ[Q 466] 1 + voice x
  apart : ∀ x y, ScoreOK k outer x → ScoreOK k outer y → Apart x y →
    voice x + voice y ≤ outer →
    lap P R R (x+y) =ₐ[outer] lap P R R x + lap P R R y

structure Echo (P : Play V) (k : ℕˢ) (R X : V.Pt) : Prop where
  near : len X R ≼ₐ[Q 466] 1
  steady : Steady P k X
  disp : ∀ x, ScoreOK k outer x →
    lap P X X x ≤ₐ[outer] lap P R R x

variable {P : Play V} {k : ℕˢ} {R X Y : V.Pt}

theorem Reference.echo (r : Reference P k R) : Echo P k R R :=
  ⟨by rw [len_self]; trop,r.steady,fun _ _ => by trop⟩

theorem Echo.half (a : Echo P k R X) (b : Echo P k R Y) :
    Echo P k R (Sync.half X Y) where
  near := by trop [a.near,b.near,len_half X Y R]
  steady := a.steady.half b.steady
  disp x hx := by
    have av (s t u : ℝˢ) (p : 0 ≤ s) (le : s ≤ (t+u)/2) :
        s^2 ≤ (t^2 + u^2)/2 := by
      nlinarith [sq_nonneg (t-u)]
    have h : lap P (Sync.half X Y) (Sync.half X Y) x ≤
        (lap P X X x + lap P Y Y x)/2 :=
      av _ _ _ (len_nonneg ..) (len_disp_half ..)
    trop only [h,a.disp x hx,b.disp x hx]

/-- Difference from desired law, positive for a deficit. -/
def residual (P : Play V) (R X Y : V.Pt) (x : ScoreVec) : ℝˢ :=
  dsq X Y + lap P R R x - lap P X Y x

theorem regular (r : Reference P k R) (a : Echo P k R X) (b : Echo P k R Y) :
    Regular k (residual P R X Y) where
  approx t := by
    have legalAux (F : Move → V.Aut) (h : Legal F) :
        Legal (fun x => X.d Y^2 + R.d (F (strike x) R)^2 - X.d (F (strike x) Y)^2) := by
      legal
    have f : Legal (fun x =>
        X.d Y^2 + R.d (P (strike x) R)^2 - X.d (P (strike x) Y)^2) := legalAux P r.legal
    have u (p : ScoreVec → topS.R) (vp : Legal p) : Legal (fun i => p (t i)) := by legal
    have : Testable Heap := by
      rw [testable_iff_card,Heap,hcard_hFin]
      change horizonH ≼ₐ[_] 1
      trop
    obtain ⟨g,h⟩ := (u _ f).approxRes
    refine ⟨g,fun x _ => ?_⟩
    have h' : g x =ₐ[topS.v] residual P R X Y (t x) := by
      simpa [residual,lap,dsq,len] using h x
    trop only [h']
  zero := by
    have u := r.steady.lap_zero r.steady
    have v := a.steady.lap_zero b.steady
    rw [dsq_self] at u
    unfold residual
    trop only [u,v]
  perm t off x hx := by
    unfold residual
    trop only [r.steady.lap_perm r.steady t off hx,
      a.steady.lap_perm b.steady t off hx]
  size x hx := by
    have t := len_tri X R Y
    rw [len_symm R Y] at t
    let s := P (strike x)
    have g := len_gap X R (s Y) (s R)
    rw [len_aut] at g
    have f : dsq R (s R) ≼ₐ[Q 466] 1 + voice x := r.bound x hx
    change (dsq X Y + dsq R (s R) - dsq X (s Y))^2 ≼ₐ[Q 466] 1 + voice x
    trop +ring only [t,g,a.near,b.near,f,
      (len X (s Y) - len R (s R)) * (len X (s Y) + len R (s R))]

theorem residual_quad (r : Reference P k R) (a : Echo P k R X) (b : Echo P k R Y)
    {x y : ScoreVec} (hx : ScoreOK k outer x) (hy : ScoreOK k outer y)
    (d : Apart x y) (small : voice x + voice y ≤ outer) :
    2*residual P R X Y x + residual P R X X y + residual P R Y Y y ≤ₐ[outer]
      residual P R X Y (x+y) + residual P R X Y (x-y) := by
  have minus := r.apart _ _ hx hy.neg d.neg (by simpa using small)
  rw [← sub_eq_add_neg] at minus
  unfold residual
  rw [dsq_self,dsq_self]
  trop only [r.apart x y hx hy d small, minus, r.steady.lap_neg r.steady hy,
    a.steady.lap_quad b.steady hx hy d small]

theorem residual_self (a : Echo P k R X)
    {x : ScoreVec} (hx : ScoreOK k outer x) :
    0 ≤ₐ[outer] residual P R X X x := by
  rw [residual,dsq_self]; trop only [a.disp x hx]

theorem pair_test (r : Reference P k R) (a : Echo P k R X) (b : Echo P k R Y) :
    PairTest k (residual P R (half X Y) (half X Y)) (residual P R X Y) where
  regA := regular r (a.half b) (a.half b)
  regF := regular r a b
  quadA _ _ h i d s := by
    trop only [residual_quad r (a.half b) (a.half b) h i d s]
  quadF _ _ h i d s := by
    trop only [residual_quad r a b h i d s,residual_self a i,residual_self b i]
  even x hx := by
    have q := dsq_quad X Y (P (strike x) X) (P (strike x) Y)
    rw [dsq_aut] at q
    have t := dsq_disp_half X Y (P (strike x))
    have i := a.steady.lap_neg b.steady hx
    have j := r.steady.lap_neg r.steady hx
    have m := a.disp x hx
    have n := b.disp x hx
    unfold residual; rw [dsq_self]
    unfold lap at *
    trop only [q,t,i,j,m,n]

/-- Cross law. -/
theorem lap_law (r : Reference P k R) (a : Echo P k R X) (b : Echo P k R Y)
    {x : ScoreVec} (h : ScoreOK k scoreBudget x) :
    lap P X Y x =ₐ[scoreBudget] dsq X Y + lap P R R x := by
  have t := pair_tiny r.retirement (pair_test r a b) x h
  unfold residual at t
  trop only [t]

theorem cross (r : Reference P k R) (a : Echo P k R X) (b : Echo P k R Y)
    {x : ScoreVec} (h : ScoreOK k scoreBudget x) {s : Move}
    (g : Realizes s (wide (dil x))) :
    dsq X (P s Y) =ₐ[scoreBudget] dsq X Y + lap P R R x := by
  trop only [a.steady.lap_of b.steady h g,lap_law r a b h]

theorem pure_sq (r : Reference P k R) (a : Echo P k R X)
    {x : ScoreVec} (h : ScoreOK k scoreBudget x) {s : Move}
    (g : Realizes s (wide (dil x))) :
    dsq X (P s X) =ₐ[scoreBudget] lap P R R x := by
  simpa using cross r a a h g

/-- Every Echo inherits the same hinge tails for pure displacements. -/
theorem tail_eq (r : Reference P k R) (a : Echo P k R X) (b : Echo P k R Y)
    {x : ScoreVec} (h : ScoreOK k scoreBudget x) {s : Move}
    (g : Realizes s (wide (dil x))) (u : topS.R) :
    (X.tail (P s X) u).val =ₐ[scoreBudget] (Y.tail (P s Y) u).val := by
  trop only [hinge_discrepancy X Y (P s) u, pure_sq r a h g, pure_sq r b h g,
    pure_sq r (a.half b) h g]

end OAI.NumberTheory.RankCircuits.Igneous.Sync
