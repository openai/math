module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Current.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-!
# Stages with animator actions

They give farms. The action on the special fiber restricts to
ordinary actors by setting correction variables zero.
No geometric conditions here.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape Animator

variable {R : Roster} {S : Shape R} {l : ℕ∞}
    {A B : R.Alg}

namespace Shape.Actor

def still (a : S.Actor l A) : S.Animator l A := ⟨a,0,0⟩

lemma map_still (a : S.Actor l A) (f : A ⟶ B) :
    Animator.map f (still a) = still (Actor.map f a) :=
  Animator.ext rfl (funext fun _ => map_zero (core.map R.p f).hom.toRingHom.mapMatrix)
    (funext fun _ => funext fun _ => map_zero (core.map R.p f).hom)

variable {a : S.Actor l A}

lemma Fits.mul_lead (ha : a.Fits 0) (hl : 0 < l) (b : S.Actor l A) (j) :
    a.lead hl j * b.lead hl j = (a*b).lead hl j :=
  Matrix.ext fun i k => by
    have h := Splice.cut_eq.mp
      (ha.lead_mul (d := 0) hl b (fun _ => dvd_zero _) j) i k
    rwa [zero_mul,zero_dvd_iff,sub_eq_zero] at h

lemma Fits.okay_zero (ha : a.Fits 0) (hl : 0 < l)
    (x : S.FlightBoard A) (r : S.FlightBag A) :
    Okay ⟨a,x,r⟩ hl 0 0 :=
  ⟨ha, fun j => by
    rw [mat,Splice.fix,zero_smul,add_zero]
    exact ⟨⟨a.lead hl j, a⁻¹.lead hl j, by rw [ha.mul_lead,mul_inv_cancel,lead_one],
      by rw [ha.inv.mul_lead,inv_mul_cancel,lead_one]⟩, rfl⟩⟩

lemma Fits.still_comp (ha : a.Fits 0) (hl : 0 < l) (b : S.Actor l A) :
    Animator.Mul hl 0 (still a) (still b) (still (a*b)) where
  a := rfl
  good j := by
    change Splice.Good 0 (a.lead hl j) (b.lead hl j) ((a*b).lead hl j) 0 0 0
    exact ⟨by simp [Splice.fix, ha.mul_lead], by simp⟩
  r _ := by rw [show (still b).r _ = 0 from rfl, Matrix.mulVec_zero, zero_add]; rfl

end Shape.Actor

/-- Animator family over the parameter line with vanishing input and
dilation on the special fiber. -/
structure Air (S : Shape R) (l : ℕ∞) extends Current S l R.line where
  d_zero {A : R.Alg} : d.app (0 : R.Coord A) = (0 : R.Coord A)
  q_zero {A : R.Alg} : q.app (0 : R.Coord A) = 0

namespace Air

variable (C : Air S l)

lemma allowed (t : R.Coord A) : Allowed t (C.q.app t) := fun f h => by
  erw [← C.q.naturality, h, C.q_zero]

def cast (a : S.Actor l A) (ha : a.Fits 0) : C.arr A :=
  ⟨(0 : R.Coord A), a.still, by
    erw [Current.Fit,C.d_zero,C.q_zero]
    exact ha.okay_zero ..⟩

lemma cast_map (a : S.Actor l A) (ha : a.Fits 0) (f : A ⟶ B) :
    C.arr.map f (C.cast a ha) =
      C.cast (Actor.map f a) (by rw [← S.map_input_zero f]; exact ha.map f) :=
  Current.Arrow.ext (map_zero (core.map R.p f).hom) (Actor.map_still ..)

lemma cast_mul (a b : S.Actor l A) (ha : a.Fits 0) (hb : b.Fits 0) :
    C.cast (a*b) (ha.mul hb) = C.comp (C.cast b hb) (C.cast a ha) rfl := by
  refine Current.Arrow.ext rfl ?_
  have h := C.mul (C.cast b hb) (C.cast a ha) rfl
  change Animator.Mul C.pos (C.d.app (0 : R.Coord A)) a.still b.still _ at h
  rw [C.d_zero] at h
  exact (ha.still_comp ..).unique h

end Air

variable {O : Layer S}

/-- Stage over a layer with animator action. -/
structure Silo (O : Layer S) (C : Air S O.level) where
  space : Space R.k
  map : space ⟶ O.space
  wind : C.gd.Action (map ≫ O.t)
  over {A : R.Alg} (a : C.arr A) (x : space A) (h) :
    map.app (wind.act a x h) = O.lift (C.q.app a.x) a.u.a (map.app x) a.fit.1
      (by rw [show O.t.app (map.app x) = a.x from h.symm]; exact C.allowed _)

namespace Silo
variable {C : Air S O.level} (M : Silo O C)


abbrev t := M.map ≫ O.t
abbrev gd := M.wind.gd

def sp : Space R.k where
  obj A := {x : M.space A // M.t.app x = (0 : R.Coord A)}
  map f x := ⟨M.space.map f x.1, by
    rw [M.t.naturality,x.2]; exact map_zero (core.map R.p f).hom⟩
  map_id x := Subtype.ext (M.space.map_id x.1)
  map_comp _ _ _ := Subtype.ext (M.space.map_comp ..)

def spMap : M.sp ⟶ O.sp where
  app x := ⟨M.map.app x.1, x.2⟩
  naturality _ _ := Subtype.ext (M.map.naturality ..)

def spAct : Reframe O.level (S.zeroInput M.sp) where
  act a x h :=
    ⟨M.wind.act (C.cast a h) x.1 x.2.symm, M.wind.app_act ..⟩
  app_act _ _ _ := rfl
  map_act f a x h := by
    apply Subtype.ext
    exact (M.wind.act_map f (C.cast a h) x.1 x.2.symm).symm.trans (M.wind.act_congr (C.cast_map ..) rfl)
  act_one x := Subtype.ext (M.wind.act_id (0 : R.Coord _) x.1 x.2.symm)
  act_mul a b x ha hb :=
    Subtype.ext (((M.wind.act_congr (C.cast_mul ..) rfl)).trans
      (M.wind.act_comp (C.cast b hb) (C.cast a ha) x.1 rfl x.2.symm))


def special : Special O where
  space := M.sp
  input := S.zeroInput _
  map := M.spMap
  act := M.spAct
  equivariant :=
    Reframe.equivariant_mk (fun _ => rfl) fun a x h =>
      Subtype.ext ((M.over (C.cast a h) x.1 x.2.symm).trans
        (O.lift_congr C.q_zero rfl rfl))

def spIncl : M.sp ⟶ M.space where
  app := Subtype.val
  naturality _ _ := rfl

def castSp : M.special.gd.arr ⟶ M.gd.arr where
  app a := ⟨(C.cast a.actor a.fits, a.src.1), a.src.2.symm⟩
  naturality f a := Subtype.ext (Prod.ext (C.cast_map a.actor a.fits f).symm rfl)

def farm : Farm O where
  space := M.space
  gd := M.gd
  t := M.t
  invariant a := (M.wind.app_act ..).trans a.2
  special := M.special
  spIncl := M.spIncl
  t_spIncl x := x.2
  gdSp := {
    arr := M.castSp
    src _ := rfl
    tgt _ := rfl
    comp a b _ := Subtype.ext (Prod.ext (C.cast_mul b.actor a.actor b.fits a.fits) rfl)
  }
end Silo
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

