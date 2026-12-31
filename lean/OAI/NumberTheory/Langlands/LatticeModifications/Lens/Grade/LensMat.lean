module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Lenses: comparing matrices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade

open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {L : Lens e U e'} {G : Type} [AddCommGroup G]
variable {R : Graded B.N G} {R' : ∀ i, Graded (B' i).N G}
variable (C : L.Grade R R')

section Ent

variable {C} {x y : L.Atom G}

variable {f g : Ent R B.A x.left y.left}
variable {f' g' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)}
variable {d : ∀ i, (B' i).Arr (x.aux' i) (x.aux' i)}

theorem EntRel.add (hf : C.EntRel x y f f') (hg : C.EntRel x y g g') :
    C.EntRel x y (f + g) (fun i => f' i + g' i) :=
  hf.car.add hg.car

theorem EntRel.neg (hf : C.EntRel x y f f') :
    C.EntRel x y (-f) (fun i => -f' i) := hf.car.neg

theorem EntRel.sum {J : Type*} {f : J → Ent R B.A x.left y.left}
    {f' : J → ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)}
    (hf : ∀ j, C.EntRel x y (f j) (f' j)) (s : Finset J) :
    C.EntRel x y (∑ j ∈ s, f j) (fun i => ∑ j ∈ s, f' j i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact C.ent_zero ..
  | insert a _ ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

end Ent

variable {C} {p q r : L.Pkt G}
variable {f : Mat R B.A p.left q.left}
variable {f' : ∀ i, Mat (R' i) (B' i).A (p.right i) (q.right i)}

theorem MatRel.ent (hf : C.MatRel p q f f') (j : p.idx) (k : q.idx) :
    C.EntRel _ _ (f.at j k) (fun i => (f' i).at j k) := hf j k

theorem MatRel.seq {g : Mat R B.A q.left r.left}
    {g' : ∀ i, Mat (R' i) (B' i).A (q.right i) (r.right i)}
    (hf : C.MatRel p q f f') (hg : C.MatRel q r g g') :
    C.MatRel p r (f.seq g) (fun i => (f' i).seq (g' i)) := by
  intro j k
  exact EntRel.sum (fun l => (hf j l).seq (hg l k)) Finset.univ

theorem MatRel.add {g : Mat R B.A p.left q.left}
    {g' : ∀ i, Mat (R' i) (B' i).A (p.right i) (q.right i)}
    (hf : C.MatRel p q f f') (hg : C.MatRel p q g g') :
    C.MatRel p q (f + g) (fun i => f' i + g' i) :=
  fun j k => (hf j k).add (hg j k)

theorem MatRel.neg (hf : C.MatRel p q f f') :
    C.MatRel p q (-f) (fun i => -f' i) := fun j k => (hf j k).neg

theorem MatRel.wr (hf : C.MatRel p q f f') (r : L.Pkt G) :
    C.MatRel (p.mul r) (q.mul r) (f.wr r.left) (fun i => (f' i).wr (r.right i)) := by
  rintro ⟨j, l⟩ ⟨k, m⟩
  by_cases h : l = m
  · subst m
    simp only [Mat.at, Mat.wr, onlyAt_same]
    exact (hf j k).wr (r.term l)
  · simp only [Mat.at, Mat.wr, onlyAt_ne _ _ h]
    exact C.ent_zero ..

theorem MatRel.wl (hf : C.MatRel p q f f') (r : L.Pkt G) :
    C.MatRel (r.mul p) (r.mul q) (f.wl r.left) (fun i => (f' i).wl (r.right i)) := by
  rintro ⟨l, j⟩ ⟨m, k⟩
  by_cases h : l = m
  · subst m
    simp only [Mat.at, Mat.wl, onlyAt_same]
    exact (hf j k).wl (r.term l)
  · simp only [Mat.at, Mat.wl, onlyAt_ne _ _ h]
    exact C.ent_zero ..

variable {d : p.AuxEnd}

theorem MatSail.wr (hf : C.MatSail p q f d f') (r : L.Pkt G) :
    C.MatSail (p.mul r) (q.mul r) (f.wr r.left) (p.dwr r d)
      (fun i => (f' i).wr (r.right i)) := by
  refine ⟨fun j => (hf.den j.1).wr (r.term j.2).cross, ?_⟩
  rintro ⟨j, l⟩ ⟨k, m⟩
  by_cases h : l = m
  · subst m
    simp only [Mat.at, Mat.wr, onlyAt_same]
    exact (hf.ent j k).wr (r.term l)
  · simp only [Mat.at, Mat.wr, onlyAt_ne _ _ h]
    exact C.entSail_zero _ _ ((hf.den j).wr (r.term l).cross)

theorem MatSail.wl (hf : C.MatSail p q f d f') (r : L.Pkt G) :
    C.MatSail (r.mul p) (r.mul q) (f.wl r.left) (r.dwl p d)
      (fun i => (f' i).wl (r.right i)) := by
  refine ⟨fun j => (hf.den j.2).wl (r.term j.1).cross, ?_⟩
  rintro ⟨l, j⟩ ⟨m, k⟩
  by_cases h : l = m
  · subst m
    simp only [Mat.at, Mat.wl, onlyAt_same]
    exact (hf.ent j k).wl (r.term l)
  · simp only [Mat.at, Mat.wl, onlyAt_ne _ _ h]
    exact C.entSail_zero _ _ ((hf.den j).wl (r.term l).cross)

variable (C p q)

theorem mat_zero : C.MatRel p q 0 (fun _ => 0) := fun _ _ => C.ent_zero ..

theorem mat_rows (a : p.idx → q.idx)
    {f : ∀ j, Ent R B.A (p.term j).left (q.term (a j)).left}
    {f' : ∀ i j, Ent (R' i) (B' i).A ((p.term j).right i) ((q.term (a j)).right i)}
    (hf : ∀ j, C.EntRel (p.term j) (q.term (a j)) (f j) (fun i => f' i j)) :
    C.MatRel p q (Mat.rows a f) (fun i => Mat.rows a (f' i)) := by
  intro j k
  by_cases h : a j = k
  · subst k
    simp only [Mat.rows_same]
    exact hf j
  · simp only [Mat.at, Mat.rows, onlyAt_ne _ _ h]
    exact C.ent_zero ..

theorem mat_cols (a : q.idx → p.idx)
    {f : ∀ k, Ent R B.A (p.term (a k)).left (q.term k).left}
    {f' : ∀ i k, Ent (R' i) (B' i).A ((p.term (a k)).right i) ((q.term k).right i)}
    (hf : ∀ k, C.EntRel (p.term (a k)) (q.term k) (f k) (fun i => f' i k)) :
    C.MatRel p q (Mat.cols a f) (fun i => Mat.cols a (f' i)) := by
  intro j k
  by_cases h : a k = j
  · subst j
    simp only [Mat.cols_same]
    exact hf k
  · simp only [Mat.at, Mat.cols, onlyAt_ne _ _ h]
    exact C.ent_zero ..

theorem mat_id : C.MatRel p p (Mat.id _ _ _) (fun _ => Mat.id _ _ _) :=
  C.mat_rows p p id (fun j => C.ent_id (p.term j))

variable {C} {x y : L.Atom G}

section
variable {d' : ∀ i, (B' i).Arr (x.aux' i) (x.aux' i)}
variable {m : Ent R B.A x.left y.left}
variable {m' : ∀ i, Ent (R' i) (B' i).A (x.right i) (y.right i)}

theorem EntSail.single (hm : C.EntSail x y m d' m') :
    C.MatSail (.single x) (.single y) (fun _ _ => m) (fun i _ => d' i)
      (fun i _ _ => m' i) :=
  ⟨fun _ => hm.den, fun _ _ => hm⟩

theorem EntRel.single (hm : C.EntRel x y m m') :
    C.MatRel (.single x) (.single y) (fun _ _ => m) (fun i _ _ => m' i) :=
  fun _ _ => hm

end
end OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade
