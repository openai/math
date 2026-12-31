module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal

/-!
# Basic calculations with frames of a torsor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Torsor

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (P Q : Torsor D G)

attribute [simp] act_one

theorem act_eq_iff (p q : P.obj X) (g) : P.act p g = q ↔ g = P.coord p q :=
  ⟨fun h => h ▸ (P.coord_act ..).symm, fun h => h ▸ P.act_coord ..⟩

theorem coord_mul (p q r : P.obj X) :
    P.coord p q * P.coord q r = P.coord p r := by
  rw [← P.act_eq_iff, P.act_mul]
  simp

@[simp] theorem coord_inv (p q : P.obj X) : (P.coord p q)⁻¹ = P.coord q p :=
  inv_eq_of_mul_eq_one_left ((P.coord_mul ..).trans (P.coord_self _))

theorem coord_act_right (p q : P.obj X) (g) : P.coord p (P.act q g) = P.coord p q * g :=
  ((P.act_eq_iff ..).mp (by rw [P.act_mul, P.act_coord])).symm

theorem coord_res (f : X ⟶ Y) (p q : P.obj Y) :
    P.coord (P.res f p) (P.res f q) = (P.coord p q).comp (locMap f) := by
  symm
  rw [← P.act_eq_iff, ← P.res_act, P.act_coord]

/-- The transport determined by choosing a point per test. -/
def law (p : (X : D.Test) → P.obj X) : TransLaw D G where
  trans {X Y} f := P.coord (p X) (P.res f (p Y))
  trans_id _ _ := by simp
  trans_comp {X Y Z} f g x := by
    have h := P.coord_mul (p X) (P.res f (p Y)) (P.res f (P.res g (p Z)))
    rw [P.coord_res, ← P.res_comp] at h
    exact DFunLike.congr_fun h.symm x

/-- Canonical frame implementing `law`. -/
def frameLaw (p : (X : D.Test) → P.obj X) : P.Frame (P.law p) where
  val := p
  natural _ := (P.act_coord ..).symm

/-- Equivariant map between torsors. -/
@[ext]
structure Hom where
  app {X : D.Test} : P.obj X → Q.obj X
  natural {X Y : D.Test} (f : X ⟶ Y) (p) : app (P.res f p) = Q.res f (app p)
  eqvt {X : D.Test} (p : P.obj X) (g) : app (P.act p g) = Q.act (app p) g

variable {P Q}
variable {S T : TransLaw D G}

namespace Frame

/-- Change the source presentation. -/
def pre (p : P.Frame T) (a : S.Hom T) : P.Frame S where
  val X := P.act (p.val X) (a.val X)
  natural f := by
    rw [P.res_act, p.natural, ← P.act_mul, ← P.act_mul]
    congr 1
    ext x
    exact (a.natural f x).symm

/-- Change of frame. -/
def change (p : P.Frame S) (q : P.Frame T) : S.Hom T where
  val X := P.coord (q.val X) (p.val X)
  natural {X Y} f x := by
    suffices P.coord (q.val X) (p.val X) * S.trans f =
        T.trans f * (P.coord (q.val Y) (p.val Y)).comp (locMap f) from
      DFunLike.congr_fun this x
    rw [← P.coord_act_right, ← p.natural]
    symm
    rw [← P.act_eq_iff, P.act_mul, ← q.natural, ← P.res_act, P.act_coord]

/-- All frames presenting P by S are changes of any given frame. -/
def changes (p : P.Frame T) : S.Hom T ≃ P.Frame S where
  toFun := p.pre
  invFun q := q.change p
  left_inv _ := by ext X; simp [pre, change]
  right_inv _ := by ext X; simp [pre, change]

/-- Push a frame forward by an equivariant map. -/
def post (p : P.Frame S) (a : P.Hom Q) : Q.Frame S where
  val X := a.app (p.val X)
  natural f := by rw [← a.natural, p.natural, a.eqvt]


/-- Morphism sending p to q when both frames have the same transport. -/
def send (p : P.Frame S) (q : Q.Frame S) : P.Hom Q where
  app {X} v := Q.act (q.val X) (P.coord (p.val X) v)
  natural {X Y} f v := by
    rw [Q.res_act, q.natural, ← Q.act_mul]
    congr 1
    symm
    rw [← P.act_eq_iff, P.act_mul, ← p.natural, ← P.res_act, P.act_coord]
  eqvt _ _ := by rw [P.coord_act_right, Q.act_mul]

@[simp] theorem send_val (p : P.Frame S) (q : Q.Frame S) (X) :
    (p.send q).app (p.val X) = q.val X := by simp [send]

@[simp] theorem send_send (p : P.Frame S) (q : Q.Frame S) (v : P.obj X) :
    (q.send p).app ((p.send q).app v) = v := by simp [send]

/-- Giving a map from P to Q is giving the image frame in Q. -/
def homEquiv (p : P.Frame S) : P.Hom Q ≃ Q.Frame S where
  toFun := p.post
  invFun := p.send
  left_inv a := by ext X v; simp [post, send, ← a.eqvt]
  right_inv _ := by ext; simp [post]

/-- All morphisms computed in frames. -/
def read (p : P.Frame S) (q : Q.Frame T) : P.Hom Q ≃ S.Hom T :=
  p.homEquiv.trans (q.changes).symm

end Frame

end Torsor

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
