module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Wing coordinates near a site

A comb permits translating the matrix coordinates by a variable
base point before cutting out a slice. We impose the key condition
of being fixed along a prescribed part of the special fibre.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

/-- Coordinate data. -/
structure Comb {R : Roster} {S : Shape R} {l : ℕ}
    (x : S.atlas l (baseAlg R.k)) where
  X : Space R.k
  inc : X ⟶ R.line ×ₛ S.atlas l
  site : X (baseAlg R.k)
  shift : X ⟶ S.atlas l

namespace Comb

variable {R : Roster} {S : Shape R} {l : ℕ} {x : S.atlas l (baseAlg R.k)}
  (c : Comb x)

local instance {A : R.Alg} : Group (S.atlas l A) :=
  inferInstanceAs (Group (S.Matrices _))

def base : c.X ⟶ S.atlas l := c.inc ≫ prod.snd ..
def time : c.X ⟶ R.line := c.inc ≫ prod.fst ..

/-- Translate based at `shift`. -/
def v : c.X ⟶ S.atlas l where
  app y := (c.shift.app y)⁻¹ * c.base.app y
  naturality f y := by
    rw [c.shift.naturality,c.base.naturality]
    change _ = Shape.Matrices.map _ (_ * _)
    erw [map_mul,map_inv]
    rfl

def jointRaw : c.X ⟶ R.line ×ₛ S.atlas l :=
  prod.lift c.time c.v

structure Sound (P : Set (S.atlas l (baseAlg R.k))) : Prop where
  raw : OpenImm c.inc
  joint : OpenImm c.jointRaw
  at_base : c.base.app c.site = x
  at_shift : c.shift.app c.site = x
  at_time : c.time.app c.site = (0 : R.Coord _)
  along (y : c.X (baseAlg R.k)) :
    c.time.app y = (0 : R.Coord _) → c.base.app y ∈ P → c.shift.app y = x

section
variable [NeZero l]

def full : c.X ⟶ R.meadow (S.Full l) :=
  c.v ≫ S.reed l

def z : c.X ⟶ R.meadow S.Rung :=
  c.full ≫ Ground.meadow.reindex (fun i => (i.1,0))

def W : c.X ⟶ R.meadow (S.Wing l) :=
  c.full ≫ Ground.meadow.reindex Subtype.val

lemma full_app_of_shift {y : c.X (baseAlg R.k)} (e : c.shift.app y = x) :
    c.full.app y = (Shape.reeds x).app (c.base.app y) := by
  change (S.reed l).app (_ * _) =
    (S.reed l).app ((S.atlas l).map (fromBase _) x⁻¹ * _)
  rw [e, fromBase_baseAlg, Space.map_id]
  rfl

lemma Sound.at_full {P} (h : c.Sound P) : c.full.app c.site = fun _ => 0 := by
  rw [full_app_of_shift _ h.at_shift,h.at_base,Shape.reeds_center]

end

variable (x)
  {U : Space R.k} (t : U ⟶ R.line) (u : U (baseAlg R.k)) (η : U ⟶ S.atlas l)

/-- Centre depending only on the parameter. -/
def byTime : Comb x where
  X := U ×ₛ S.atlas l
  inc := prod.map t (𝟙 _)
  site := (u, x)
  shift := prod.fst .. ≫ η

lemma raw_byTime :
    IsPullback (prod.fst ..) (byTime x t u η).inc t (prod.fst ..) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro _ _ _ a b
    have := congrArg Prod.snd b; exact Prod.ext a this
  · exact fun _ a b e => ⟨(a,b.2),rfl,Prod.ext e rfl⟩

lemma joint_byTime :
    IsPullback (prod.fst ..) (byTime x t u η).jointRaw t (prod.fst ..) := by
  refine isPullback_of_app rfl ?_ ?_
  · rintro _ ⟨a,b⟩ ⟨a',b'⟩ h h'
    change a = a' at h
    cases h
    exact Prod.ext rfl
      (mul_left_cancel (a := (η.app a)⁻¹) (congrArg Prod.snd h'))
  · intro _ a b e
    exact ⟨(a,η.app a * b.2),rfl,Prod.ext e (inv_mul_cancel_left ..)⟩

lemma sound_byTime (ht : OpenImm t) (hu : t.app u = (0 : R.Coord _)) (he : η.app u = x)
    (P) : (byTime x t u η).Sound P where
  raw := ht.base (raw_byTime ..)
  joint := ht.base (joint_byTime ..)
  at_base := rfl
  at_shift := he
  at_time := hu
  along y hy _ := by
    let := ht.mono
    exact (congrArg η.app (app_injective t (hy.trans hu.symm))).trans he

end Comb

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
