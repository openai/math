/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Venue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Pas Tally
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S : NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S]

/-- A statistic replayed from scalar lanes. -/
structure Track (x : (S ⟶ᵢ S) → G.R) : Prop where
  reg : Legal x
  fold : x (iid S) =ₐ[2] rexpect (HDist.unif S) (fun i => x (iconst _ i))

namespace Track

lemma const (c : G.R) : Track (fun _ : S ⟶ᵢ S => c) :=
  ⟨by legal, by rw [rexpect_const (HDist.unif S) c]; exact .refl _⟩

variable {x y : (S ⟶ᵢ S) → G.R}
variable (p : Track x)
include p

omit [Testable S] in
lemma rail : Legal (fun i => x (iconst _ i)) := by
  legal_intro I i hi
  exact p.reg.map (x := fun j => iconst S (i j)) (by legal)

lemma mul {a : G.R} (m : a ≼ 1) : Track (fun j => a * x j) := by
  have lx := p.reg
  refine ⟨by legal,?_⟩
  rw [rexpect,reval_mul _ _ p.rail,← rexpect]
  trop +ring only [m,p.fold,a * (x (iid S) - rexpect (HDist.unif S) (fun i => x (iconst _ i)))]

variable (q : Track y)
include q

omit p q in
lemma mono {f g : S → G.R} (lf : Legal f) (lg : Legal g) (h : ∀ i, f i ≤ₐ[2] g i) :
    rexpect (HDist.unif S) f ≤ₐ[2] rexpect (HDist.unif S) g := by
  focus_sum; exact h

lemma le (h : ∀ i, x (iconst _ i) ≤ₐ[2] y (iconst _ i)) :
    x (iid S) ≤ₐ[2] y (iid S) := by
  apply p.fold.le.trans
  refine AlmostLE.trans ?_ q.fold.symm.le
  exact mono p.rail q.rail h

lemma eq (h : ∀ i, x (iconst _ i) =ₐ[2] y (iconst _ i)) :
    x (iid S) =ₐ[2] y (iid S) :=
  (p.le q (fun i => (h i).le)).antisymm (q.le p (fun i => (h i).symm.le))

lemma add : Track (fun j => x j + y j) := by
  have lx := p.reg
  have ly := q.reg
  refine ⟨by legal, ?_⟩
  rw [rexpect,reval_add _ p.rail q.rail,← rexpect, ← rexpect]
  trop only [p.fold,q.fold]

lemma sub : Track (fun j => x j - y j) := by
  have lx := p.reg
  have ly := q.reg
  refine ⟨by legal, ?_⟩
  rw [rexpect,reval_sub _ p.rail q.rail,← rexpect, ← rexpect]
  trop only [p.fold,q.fold]

end Track

namespace Venue
variable {b : Board S V} {X Y : (S ⟶ᵢ S) → V.Flag}
variable (v : Venue g b)
include v

omit v [HIdx S] [Nonempty S.El] in
lemma relax {x y : G.R} (h : x =ₐ[G.res g.v] y) : x =ₐ[2] y := by rtrop only [h]

lemma ntr (p : Book g b X) : Track (fun j => (X j).ntr) :=
  have : Legal X := p.reg
  ⟨by legal, relax (p.parcel v).tr⟩

lemma sq (p : Book g b X) (q : Book g b Y) : Track (fun j => (X j).nd (Y j) ^ 2) :=
  have : Legal X := p.reg
  have : Legal Y := q.reg
  ⟨by legal, relax ((p.parcel v).d_sq (q.parcel v))⟩

lemma nowe (p : Book g b X) (q : Book g b Y) : Track (fun j => (X j).nowe (Y j) 0) :=
  have : Legal X := p.reg
  have : Legal Y := q.reg
  ⟨by legal, relax ((p.parcel v).owe (q.parcel v) (by trop))⟩

end Venue
end OAI.NumberTheory.RankCircuits.Collision
