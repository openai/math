module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Stamp
public import OAI.NumberTheory.Langlands.Mor.Regular

/-!
# Spark: shipping actual badges to the wage gear

One year, independently of the season (terrain). Data are allowed to
refer to specific zooms. The `seed` is the generic cut witnessing the
ordinary quotient lattice to be the kernel cut after reduction (in
the reversed orientation).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Epic Mirror Supply
open scoped Ac

lemma CatWords.zoom_in {A B C : Badges} (h : CatWords A B C) (z : Badge → ℕ) :
    CatWords (A.withZoom z) (B.withZoom z) (C.withZoom z) where
  disj := Finset.disjoint_left.mpr (by
    rintro ⟨_, _⟩ a b
    exact Finset.disjoint_left.mp h.disj
      (Badges.mem_withZoom.mp a).1 (Badges.mem_withZoom.mp b).1)
  eq := by rw [← h.eq]; exact (Finset.image_union ..).symm

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

structure Spark (S : FieldSetup F) (D : Vox R p C)
    (z : Badge → ℕ) (g : Gear) (b : Book g.N Badge) where
  amb : Book g.N Badge
  stamp (A : Badges) : Stamp g (amb.v A) (D.parcel S (A.withZoom z))
  send (A : Badges) : Mor (amb.v A) (b.v A)
  seed (A : Badges) : Sb (gen C (D.parcel S (A.withZoom z)))

namespace Spark

variable {S : FieldSetup F} {D : Vox R p C} {z : Badge → ℕ}
  {g : Gear} {b : Book g.N Badge} (k : Spark S D z g b)

structure Good (q : Fuel) (mask : Badges) : Prop where
  shifts A : A ⊆ mask → (k.stamp A).Shifts
  factor A : A ⊆ mask → (k.stamp A).factor = q.ribbon (A.withZoom z)
  epi A : A ⊆ mask → (k.send A).SplitEpi
  ker A : A ⊆ mask → (g.c.ev.map (k.send A)).ker = (k.stamp A).red (k.seed A)
  square {A B E} : CatWords A B E → E ⊆ mask →
    k.amb.mul A B E ≫ₐ k.send E = (k.send A ⊗ₐ k.send B) ≫ₐ b.mul A B E
  weaves {A B E} (h : CatWords A B E) : E ⊆ mask →
    (k.stamp A).Weaves (k.stamp B) (k.stamp E)
      (fun m n => D.weave.act (stack.merge _ (h.zoom_in z)) (D.weave.mul m n))
      (k.amb.mul A B E)

end Spark
end OAI.NumberTheory.Langlands.LatticeModifications
