module

public import OAI.NumberTheory.Langlands.AG.WP.Pullback
public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace

/-!
# Strict assembly in base-change squares

Choose lifts for Grassmann and WP pullbacks so coordinates are identified
by defeq if the base equation is defeq. Also for direction products in
the special case of starting bundles over a point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands


open Langlands.AG _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {A : CommAlgCat.{0} k}
variable {I : Type}

namespace AG.Grass

variable {M : QC X} {r : ℕ} (a : Y ⟶ X)

def assemblePt (y : Y A) (x : Grass M r A) (h : x.base = a.app y) :
    Grass ((QC.pull a).obj M) r A :=
  ⟨y, show QuotientPoint A (M.obj (a.app y)) r from h ▸ x.pt⟩

lemma assemblePt_pullback (y : Y A) (x : Grass M r A) (h) :
    (pullback a M r).app (assemblePt a y x h) = x := by
  rcases x with ⟨x, p⟩
  change x = _ at h
  subst x
  rfl

def assemble (u : Z ⟶ Y) (v : Z ⟶ Grass M r) (h : v ≫ π M r = u ≫ a) :
    Z ⟶ Grass ((QC.pull a).obj M) r where
  app x := assemblePt a (u.app x) (v.app x) (congrArg (·.app x) h)
  naturality φ x := (isPullback a M r).app_ext
    (by erw [(pullback a M r).naturality, assemblePt_pullback, assemblePt_pullback, v.naturality])
    (u.naturality ..)

end AG.Grass

namespace AG.WP

variable [Finite I] {w : Weights I} {E : I → QC X} (a : Y ⟶ X)

def assemblePt (y : Y A) (x : space w E A) (h : (π w E).app x = a.app y) :
    space w (pulled a E) A :=
  ⟨Grass.assemblePt a y x.1 h,
    (locus_base w a E _).mp (by
      have e : (ambBase w a E).app (Grass.assemblePt a y x.1 h) = x.1 :=
        Grass.assemblePt_pullback ..
      rw [e]
      exact x.2)⟩

lemma assemblePt_pullback (y : Y A) (x : space w E A) (h) :
    (pullback w a E).app (assemblePt a y x h) = x :=
  Subtype.ext (Grass.assemblePt_pullback ..)

def assemble (u : Z ⟶ Y) (v : Z ⟶ space w E) (h : v ≫ π w E = u ≫ a) :
    Z ⟶ space w (pulled a E) where
  app x := assemblePt a (u.app x) (v.app x) (congrArg (·.app x) h)
  naturality φ x := (isPullback w a E).app_ext
    (by rw [(pullback w a E).naturality, assemblePt_pullback, assemblePt_pullback, v.naturality])
    (u.naturality ..)

end AG.WP

namespace LatticeModifications.DirSpace
open Space
variable {E : I → QC (pt k)}

def assemble (u : Z ⟶ Y) (v : Z ⟶ DirSpace E) :
    Z ⟶ DirSpace (fun i => (QC.pull Y.toPt).obj (E i)) :=
  wide.lift _ u (fun i => Grass.assemble Y.toPt u (v ≫ proj E i) rfl) (fun _ => rfl)

lemma assemble_pullback (u : Z ⟶ Y) (v : Z ⟶ DirSpace E) :
    assemble u v ≫ pullback E Y.toPt = v :=
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
