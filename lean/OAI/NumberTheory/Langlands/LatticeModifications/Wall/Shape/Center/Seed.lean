module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.GD
public import OAI.NumberTheory.Langlands.AG.Wing.Stem
public import OAI.NumberTheory.Langlands.AG.GD.Invariance
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! # Ordinary center ideal -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open AG Wing

variable {R : Roster} {S : Shape R} {l : ℕ∞} {A B : R.Alg}

def front (hl : 0 < l) (x : S.table l A) : S.Matrices A :=
  Matrices.map (JetRing.residue hl) x

lemma front_map (hl : 0 < l) (φ : A ⟶ B) (x : S.table l A) :
    front hl ((S.table l).map φ x) = Matrices.map φ.hom.toRingHom (front hl x) :=
  congrArg (fun f => Matrices.map f x) <|
    show (JetRing.residue hl).comp (JetRing.map φ.hom.toRingHom) =
      φ.hom.toRingHom.comp (JetRing.residue hl) from
    RingHom.ext fun _ => JetRing.residue_map ..

variable (c : S.Center) (hl : 0 < l)

def seed (c : S.Center) (hl : 0 < l) : Stem (S.table l) c.a.Cells where
  x i := {
    eval x := c.chisel (front hl x) i
    naturality := by
      rintro C D x y φ rfl
      rw [front_map]
      exact c.map_chisel (front hl x) φ.hom.toRingHom i }

lemma mem_seed (x : S.table l A) :
    (c.seed hl).ideal.zeros.mem x ↔ c.chisel (front hl x) = 0 :=
  ((c.seed hl).mem_C x).trans (funext_iff).symm

lemma seed_keeps : (S.dance l).gd.KeepsIdeal (c.seed hl).ideal := by
  apply GD.keepsIdeal_of_le
  apply QIdeal.zeros_le_iff.mp
  rintro A ⟨g,x⟩
  change (c.seed hl).ideal.zeros.mem x → (c.seed hl).ideal.zeros.mem ((S.dance l).act g x)
  rw [mem_seed, mem_seed]
  exact (c.chisel_erase g.property (twistOrd ..) x (JetRing.residue hl)
    (fun i => by simp [tagsOrd,ZeroCast.eq_zero])).mpr

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
