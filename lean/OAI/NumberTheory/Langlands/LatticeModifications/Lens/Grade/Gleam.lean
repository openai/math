module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Through synchronized packets

Whiskering a pair of arrows through matched packets, following the
LensGrade and LensMat proofs for vertical comparison of raw values.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {L : Lens e U e'} {G : Type} [AddCommGroup G]
variable {R : Graded B.N G} {R' : ∀ i, Graded (B' i).N G}
variable (C : L.Grade R R') (P : AF.Pairs L.E L.E)

section
variable {X Y Z : B.N} {X' Y' Z' : ∀ i, (B' i).N} {g h k : G}
  (x : L.Cross X X') (y : L.Cross Y Y')

def CarGleam (f f' : ∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)) :=
  L.Gleam P x (L.tensor y (C.v g)) (fun i => (f i).arr) (fun i => (f' i).arr)

theorem gleam_pure {f f'} (hf : L.Gleam P x y f f') :
    C.CarGleam P x y (fun i => Car.pure _ _ (f i)) (fun i => Car.pure _ _ (f' i)) :=
  hf.seq ((C.eta y).rel.gleam P)

variable {C P x y}

variable {f f' : ∀ i, Car (R' i) (B' i).A g (X' i) (Y' i)}

theorem CarGleam.arr (hf : C.CarGleam P x y f f') :
    L.Gleam P x (L.tensor y (C.v g)) (fun i => (f i).arr) (fun i => (f' i).arr) := hf

theorem CarGleam.regrade (hf : C.CarGleam P x y f f') (a : g = h) :
    C.CarGleam P x y (fun i => (f i).regrade a) (fun i => (f' i).regrade a) := by
  cases a
  exact hf

theorem CarGleam.act (hf : C.CarGleam P x y f f') (a : h + g = k) :
    L.Gleam P (L.tensor x (C.v h)) (L.tensor y (C.v k))
      (fun i => (f i).act a) (fun i => (f' i).act a) :=
  (hf.arr.wr _).seq ((C.join y a).rel.gleam P)

theorem CarGleam.whiskL (hf : C.CarGleam P x y f f') (z : L.Cross Z Z') :
    C.CarGleam P (L.tensor z x) (L.tensor z y)
      (fun i => (f i).whiskL (Z' i)) (fun i => (f' i).whiskL (Z' i)) :=
  (hf.arr.wl z).seq ((L.assoc_inv ..).rel.gleam P)

theorem CarGleam.whiskR (hf : C.CarGleam P x y f f') (z : L.Cross Z Z') :
    C.CarGleam P (L.tensor x z) (L.tensor y z)
      (fun i => (f i).whiskR (Z' i)) (fun i => (f' i).whiskR (Z' i)) :=
  ((L.braid x z).rel.gleam P).seq
    ((hf.whiskL z).arr.seq (((L.braid_inv y z).wr _).rel.gleam P))

end

section
variable (x y : L.Atom G)

def EntGleam (f f' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)) :=
  C.CarGleam (g := y.g - x.g) P x.cross y.cross f f'

theorem gleam_zero :
    C.EntGleam P x y (fun _ => 0) (fun _ => 0) :=
  (L.rel_zero ..).gleam P

theorem gleam_ofEq (a : x.g = y.g) {f f'} (hf : L.Gleam P x.cross y.cross f f') :
    C.EntGleam P x y (fun i => Ent.ofEq _ _ a (f i)) (fun i => Ent.ofEq _ _ a (f' i)) :=
  (C.gleam_pure P _ _ hf).regrade (show 0 = y.g-x.g by rw [a,sub_self])

variable {C P x y} {f f' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)}

theorem EntGleam.car (hf : C.EntGleam P x y f f') : C.CarGleam (g := y.g - x.g) P x.cross y.cross f f' :=
  hf

theorem EntGleam.eval (hf : C.EntGleam P x y f f') :
    L.Duo P (C.value x) (C.value y) (fun i => (f i).eval) (fun i => (f' i).eval) :=
  (hf.car.act (show x.g + (y.g-x.g) = y.g by rw [add_comm, sub_add_cancel])).duo

theorem EntGleam.wr (hf : C.EntGleam P x y f f') (z : L.Atom G) :
    C.EntGleam P (x.mul z) (y.mul z)
      (fun i => (f i).wr (z.right i)) (fun i => (f' i).wr (z.right i)) :=
  (hf.car.whiskR z.cross).regrade (add_sub_add_right_eq_sub y.g x.g z.g).symm

theorem EntGleam.wl (hf : C.EntGleam P x y f f') (z : L.Atom G) :
    C.EntGleam P (z.mul x) (z.mul y)
      (fun i => (f i).wl (z.right i)) (fun i => (f' i).wl (z.right i)) :=
  (hf.car.whiskL z.cross).regrade (add_sub_add_left_eq_sub y.g x.g z.g).symm

end

variable (p q : L.Pkt G)

def MatGleam (f f' : ∀ i, Mat (R' i) (B' i).A (p.right i) (q.right i)) :=
  ∀ j k, C.EntGleam P (p.term j) (q.term k) (fun i => (f i).at j k) (fun i => (f' i).at j k)

variable {C P p q} {f f' : ∀ i, Mat (R' i) (B' i).A (p.right i) (q.right i)}

theorem MatGleam.wr (hf : C.MatGleam P p q f f') (r : L.Pkt G) :
    C.MatGleam P (p.mul r) (q.mul r) (fun i => (f i).wr (r.right i))
      (fun i => (f' i).wr (r.right i)) := by
  rintro ⟨j,l⟩ ⟨k,m⟩
  by_cases h : l = m
  · subst m
    simp only [Mat.at, Mat.wr, onlyAt_same]
    exact (hf j k).wr (r.term l)
  · simp only [Mat.at, Mat.wr, onlyAt_ne _ _ h]
    exact C.gleam_zero ..

theorem MatGleam.wl (hf : C.MatGleam P p q f f') (r : L.Pkt G) :
    C.MatGleam P (r.mul p) (r.mul q) (fun i => (f i).wl (r.right i))
      (fun i => (f' i).wl (r.right i)) := by
  rintro ⟨l,j⟩ ⟨m,k⟩
  by_cases h : l = m
  · subst m
    simp only [Mat.at, Mat.wl, onlyAt_same]
    exact (hf j k).wl (r.term l)
  · simp only [Mat.at, Mat.wl, onlyAt_ne _ _ h]
    exact C.gleam_zero ..

end OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade
