module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Payload

/-!
# Loading a cycle with constant payload
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [ChartChow R.k]
variable {P : Payload R.k} {X X' Y Y' : Space R.k}
variable {a : Y ⟶ X} {b : Y ⟶ P.space} {a' : Y' ⟶ X'} {b' : Y' ⟶ P.space}
variable {i : X' ⟶ X} {j : Y' ⟶ Y} {n n' m m' : ℤ}

/-- Loading. -/
abbrev load (P : Payload R.k) {b : Y ⟶ P.space}
    (r : Rect a b) (m : ℤ) (z : ECy X n) : ECy Y m :=
  ECy.cap (P.op.base r.flip) m z

variable [Good (pt R.k)]

lemma load_degree (hp : P.Valid) (r : Rect a b) (e : n + P.dim = m) :
    (P.op.base r.flip).HasDegree (n-m) := by
  rw [show n - m = -P.dim by omega]
  exact hp.degree.base _

omit [Good (pt R.k)] [ChartChow R.k] in
lemma load_base (P : Payload R.k) {b : Y ⟶ P.space} {b' : Y' ⟶ P.space}
    (r : Rect a b) (r' : Rect a' b')
    (t : IsPullback a' j i a) (v : j ≫ b = b') :
    (P.op.base r.flip).base t.flip = P.op.base r'.flip := by
  subst b'
  exact Op.base_base ..


variable [Sound R] [ChartDimAPI R.k]

variable (hp : P.Valid)
include hp

omit [Sound R] in
lemma load_proper (r : Rect a b) : PQPProper a :=
  hp.proper.base r.flip

omit [Sound R] in
lemma load_charted (r : Rect a b) (hx : Charted X) : Charted Y :=
  rect_charted r hx hp.pqp.charted

lemma load_dim (r : Rect a b) (hx : Charted X) (dx : DimLE X n) (e : n + P.dim = m) :
    DimLE Y m := by
  subst m
  exact Sound.rect_dim r hx hp.pqp.charted dx hp.dim

lemma load_room : Cup.Tether.Room (toPt P.space) (-P.dim) where
  charted s hx := load_charted hp s.flip hx
  dim s hx dx := load_dim hp s.flip hx dx (by omega)

variable [ECyAPI R.k]

lemma push_load (r : Rect a b) (r' : Rect a' b')
    (t : IsPullback a' j i a) (v : j ≫ b = b')
    (hx : Charted X) (hx' : Charted X') (hi : PQPProper i)
    (dx : DimLE X n) (dx' : DimLE X' n) (e : n + P.dim = m)
    (z : ECy X' n) :
    ECy.push j (load P r' m z) = load P r m (ECy.push i z) := by
  rw [load, load, ECy.cap_push hx (load_charted hp r hx) hx' (load_charted hp r' hx')
    (load_proper hp r).rep (load_dim hp r hx dx e) (load_dim hp r' hx' dx' e)
    (load_degree hp r e) hi t.flip, load_base P r r' t v]

lemma cap_load (r : Rect a b) (r' : Rect a' b')
    (t : IsPullback a' j i a) (v : j ≫ b = b')
    (hx : Charted X) (hx' : Charted X') (hi : PQPRep i)
    (dx : DimLE X n) (dx' : DimLE X' n')
    (e : n + P.dim = m) (e' : n' + P.dim = m')
    {α : Op i} (hα : α.HasDegree (n - n')) (z : ECy X n) :
    ECy.cap (α.base t) m' (load P r m z) = load P r' m' (ECy.cap α n' z) := by
  rw [load, ECy.cap_comm hx hx' (load_charted hp r hx) (load_charted hp r' hx')
    hi (load_proper hp r).rep dx' (load_dim hp r hx dx e)
    (load_dim hp r' hx' dx' e') (by omega) hα (load_degree hp r e) t,
    load_base P r r' t v]

lemma pull_load [MiniEtaleAPI R.k] (r : Rect a b) (r' : Rect a' b')
    (t : IsPullback a' j i a) (v : j ≫ b = b')
    (hx : Charted X) (hx' : Charted X') (hi : MiniEtale i)
    (dx : DimLE X n) (e : n + P.dim = m)
    (z : ECy X n) :
    ECy.pull j (load P r m z) = load P r' m (ECy.pull i z) := by
  have hy := load_charted hp r hx
  rw [load, hi.pull_cap (hi.base hx' hx hy t) hx hy hx' (load_charted hp r' hx')
    (load_proper hp r).rep (load_dim hp r hx dx e) (load_degree hp r e) t.flip,
    load_base P r r' t v]

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
