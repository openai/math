module

import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Augment

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.LooseCubes

/-!
# Product of positive cubes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Cube Filter
namespace Weave
variable {n m k : ℕ}
variable {U : UFrame I} {ι : Type} {P : Program M U Idle ι}
variable {X : Board M Idle n} {Y : Board M Idle m}

@[implicit_reducible]
def stitch (X : Board M Idle n) (Y : Board M Idle m)
    (a : Vtx k →o Vtx n) (b : Vtx k →o Vtx m) : Board M Idle k where
  obj i := X.obj (a i) * Y.obj (b i)
  map h := ((X.map (a.monotone h)).wr _).seq ((Y.map (b.monotone h)).wl _)

/-- Disjointness of label inventories and of arrow regions across two cubes. -/
structure Across (U : UFrame I) (r t : Region M)
    (X : Board M Idle n) (Y : Board M Idle m) : Prop where
  fresh (i j) : Fresh U (X.obj i).box (Y.obj j).box
  left : RunsAt U r X
  right : RunsAt U t Y
  apart : ∀ᶠ i in U.f, Disjoint (r i) (t i)

variable {r t : Region M}
variable (d : Across U r t X Y)
include d

lemma uses (a : Vtx k →o Vtx n) (b : Vtx k →o Vtx m) :
    RunsAt U (fun i => r i ⊔ t i) (stitch X Y a b) :=
  fun _ _ _ =>
  MX.Uses.seq (((d.left _ _ _).wr _).mono (.of_forall fun _ => le_sup_left))
    (((d.right _ _ _).wl _).mono (.of_forall fun _ => le_sup_right))

lemma comm (x : X.Comm U) (y : Y.Comm U)
    (a : Vtx k →o Vtx n) (b : Vtx k →o Vtx m) :
    (stitch X Y a b).Comm U where
  id i := by
    refine (((x.id _).wr _).seq ((y.id _).wl _)).trans ?_
    rw [MX.wr_id, MX.wl_id, MX.id_seq]
    exact .refl _
  seq h j := by
    refine MX.Same.trans ?_
      (((x.seq (a.monotone h) (a.monotone j)).wr _).seq
        ((y.seq (b.monotone h) (b.monotone j)).wl _))
    dsimp only [stitch]
    rw [MX.wr_seq, MX.wl_seq, MX.assoc, MX.assoc]
    refine MX.Same.seq (.refl _) ?_
    rw [← MX.assoc, ← MX.assoc]
    exact (((d.left _ _ _).interchange (d.right _ _ _) d.apart).symm).seq (.refl _)

omit d

structure Laws (P : Program M U Idle ι) : Prop where
  wr {p q f} : P.Go false p q f → ∀ s, P.Go false (p*s) (q*s) (f.wr s.box)
  compat {p q : P.Packet} : Fresh U p.val.box q.val.box → Compatible p q

section

variable (h : Laws P) (x : P.Runs X) (y : P.Runs Y)
include d h x y

lemma runs (a : Vtx k →o Vtx n) (b : Vtx k →o Vtx m) :
    P.Runs (stitch X Y a b) := by
  have c i j := h.compat (p := x.cube.obj i) (q := y.cube.obj j) (d.fresh i j)
  exact {
    ok := fun _ => c _ _
    go := fun e => .seq (c _ _) (h.wr (x.go (a.monotone e)) _)
      (.wl (y.ok _) (y.ok _) (x.ok _) (y.go (b.monotone e)))
    comm := comm d x.comm y.comm a b
  }

lemma fixed (i : Vtx n) :
    (runs d h x y (OrderHom.const (Vtx m) i) .id).cube =
      acted y.cube (x := x.cube.obj i) (fun j => h.compat (d.fresh i j)) := by
  rw [← y.cube_wl]
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro u v e
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine P.arrow_congr _ _ ((((x.comm.id i).wr _).seq (.refl _)).trans ?_)
  erw [MX.wr_id, MX.id_seq]
  exact .refl _

end

def hi (m k : ℕ) : Vtx (m+k) →o Vtx k :=
  ⟨fun u i => u (Fin.natAdd m i), fun _ _ e _ => e _⟩

def lo (m k : ℕ) : Vtx (m+k) →o Vtx m :=
  ⟨fun u i => u (Fin.castAdd k i), fun _ _ e _ => e _⟩

def snoc (k : ℕ) (b : Bool) : Vtx k →o Vtx (k+1) :=
  ⟨face (Fin.last _) b, fun _ _ e => (Cube.face_le ..).mpr ⟨le_rfl,e⟩⟩

lemma lo_snoc (m k) (b) : (lo m (k+1)).comp (snoc (m+k) b) = lo m k := by
  ext u i
  change face _ _ u (Fin.castAdd k i).castSucc = _
  simp [face]
  rfl

lemma hi_snoc (m k) (b) : (hi m (k+1)).comp (snoc (m+k) b) = (snoc k b).comp (hi m k) := by
  ext u i
  change face (Fin.last _) b u (Fin.natAdd m i) =
    face (Fin.last _) b (hi m k u) i
  cases i using Fin.lastCases with
  | last =>
    change face _ _ _ (Fin.last _) = _
    simp [face]
  | cast i =>
    change face _ _ _ (Fin.natAdd m i).castSucc = _
    simp only [face, Fin.insertNth_last, cast_eq, Fin.snoc_castSucc]
    rfl

/-- The axes for X are the last n. -/
@[implicit_reducible]
def product (X : Board M Idle n) (Y : Board M Idle m) :=
  stitch X Y (hi m n) (lo m n)

theorem positive
    (d : Across U r t X Y)
    (h : Laws P) (x : P.Runs X) (y : P.Runs Y)
    (pos : ∀ {k : ℕ}, (Vtx k ⥤ P.Packet) → Prop)
    (faces : ∀ {k} {Z : Vtx (k+1) ⥤ P.Packet} (i : Fin (k+1)),
      (∀ b, pos (faceF i b ⋙ Z)) → pos Z)
    (base : ∀ (i : Vtx n) (w : ∀ j, Compatible (x.cube.obj i) (y.cube.obj j)),
      pos (acted _ w)) :
    pos (runs d h x y (hi m n) (lo m n)).cube := by
  suffices ∀ k (f : Vtx k →o Vtx n),
    pos (runs d h x y (f.comp (hi m k)) (lo m k)).cube from this n .id
  intro k
  induction k with
  | zero =>
    intro f
    have : f.comp (hi m 0) = OrderHom.const _ (f ⊥) := by
      apply OrderHom.ext
      funext u
      exact congrArg f (Subsingleton.elim _ _)
    rw [this]
    change pos (runs d h x y (OrderHom.const (Vtx m) (f ⊥)) .id).cube
    rw [fixed d h x y]
    exact base _ _
  | succ k ih =>
    intro f
    apply faces (Fin.last (m+k))
    intro b
    change pos (runs d h x y
      (f.comp ((hi m (k+1)).comp (snoc (m+k) b)))
      ((lo m (k+1)).comp (snoc (m+k) b))).cube
    rw [hi_snoc, lo_snoc]
    exact ih (f.comp (snoc k b))

theorem product_support (d : Across U r t X Y) :
    RunsAt U (fun i => r i ⊔ t i) (product X Y) :=
  uses d _ _

lemma laws (a : S.Ideal) : Laws S.book :=
  ⟨go_wr, compat a⟩

lemma lawsL (a : S.Ideal) : Laws S.bookL :=
  ⟨fun e s => goL.mp (go_wr (goL.mpr e) s), compatL a⟩

open DG

theorem product_runs (a : S.Ideal) (d : Across S.U r t X Y)
    (x : S.book.Runs X) (y : S.book.Runs Y) : S.book.Runs (product X Y) :=
  runs d (laws a) x y _ _

theorem product_positive [Serre.Available.{0}] (b : S.Bright)
    (a : S.Ideal) (d : Across S.U r t X Y)
    (x : S.book.Runs X) (y : S.book.Runs Y) (p : S.Positive y.cube) :
    S.Positive (product_runs a d x y).cube :=
  positive d (laws a) x y _ Positive.of_faces (fun _ w => p.translate b w)

theorem product_runsL (a : S.Ideal) (d : Across S.U r t X Y)
    (x : S.bookL.Runs X) (y : S.bookL.Runs Y) : S.bookL.Runs (product X Y) :=
  runs d (lawsL a) x y _ _

theorem product_positiveL [Serre.Available.{0}] (b : S.BrightL)
    (a : S.Ideal) (d : Across S.U r t X Y)
    (x : S.bookL.Runs X) (y : S.bookL.Runs Y) (p : S.PositiveL y.cube) :
    S.PositiveL (product_runsL a d x y).cube :=
  positive d (lawsL a) x y _ PositiveL.of_faces (fun _ w => p.translate b w)

theorem Across.symm (d : Across U r t X Y) : Across U t r Y X where
  fresh i j := (d.fresh j i).mono fun _ h => h.symm
  left := d.right
  right := d.left
  apart := d.apart.mono fun _ h => h.symm

/-- Thus product-ready disjointness propagates. For strict runs, use Inclusion.runs. -/
theorem product_across {Z : Board M Idle k} {u : Region M}
    (x : S.bookL.Runs X) (y : S.bookL.Runs Y)
    (d : Across S.U r t X Y) (e : Across S.U r u X Z) (f : Across S.U t u Y Z) :
    Across S.U (fun i => r i ⊔ t i) u (product X Y) Z where
  left := product_support d
  right := e.right
  apart := (e.apart.and f.apart).mono fun _ h => disjoint_sup_left.mpr h
  fresh i j := by
    have c := (boundL (x.cube.obj (hi m n i))).clean.use_mul
      (boundL (y.cube.obj (lo m n i))).clean
    filter_upwards [e.fresh (hi m n i) j, f.fresh (lo m n i) j, c] with _ a b s
    exact (disjoint_sup_left.mpr ⟨a,b⟩).mono_left s

end Weave

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
