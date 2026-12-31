module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.NumberTheory.Langlands.ULPlan.Map
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Step of coefficient hearts

Core ingredient: a placement of an individual object in a step
(clasp). Predicate that two maps match under clasps. Main application:
a raw coefficient transfer over possibly-repeating raw components (lens).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart

open scoped Ac

variable {I : Type} (U : UFrame I) (H : I → Heart)

/-- The step plan. -/
abbrev plan := U.ranked (fun i => (H i).C)

variable [Serre.Available.{0}]

/-- The step heart. -/
@[instance_reducible] def step : Heart where
  C := (plan U H).cat

variable {U H}

/-- Placement of an object into a step under an additive functor.
Unlike just a representative, retains a particular isomorphism. -/
structure Clasp {G : Ac.{0}} (E : AF G (step U H).C)
    (X : G) (X' : ∀ i, (H i).C) where
  ok : (plan U H).ok X'
  iso : IsoA (E X) ((plan U H).obj X' ok)

namespace Clasp

variable {G : Ac.{0}} {E : AF G (step U H).C}
variable {X Y Z : G} {X' Y' Z' : ∀ i, (H i).C}
variable (x : Clasp E X X') (y : Clasp E Y Y') (z : Clasp E Z Z')

/-- Limit of the specified representatives. -/
@[instance_reducible] def obj : (step U H).C := (plan U H).obj X' x.ok


/-- Transport an arrow from the source. -/
def lift (f : Mor X Y) : Mor x.obj y.obj :=
  x.iso.inv ≫ₐ E.map f ≫ₐ y.iso.hom

/-- Arrow represented by given arrows of representatives. -/
def map (f' : ∀ i, Mor (X' i) (Y' i)) : Mor x.obj y.obj :=
  (plan U H).map x.obj y.obj f'

/-- Arrows matching under the clasps. -/
def Rel (f : Mor X Y) (f' : ∀ i, Mor (X' i) (Y' i)) : Prop :=
  x.map y f' = x.lift y f

/-- Representing an arrow, with a denominator on the source. -/
structure Sail (f : Mor X Y) (p : ∀ i, Mor (X' i) (X' i))
    (g : ∀ i, Mor (X' i) (Y' i)) : Prop where
  isIso : (x.map x p).IsIso
  eq : x.map x p ≫ₐ x.lift y f = x.map y g

@[simp] theorem lift_aid : x.lift x (aid X) = aid _ := by simp [lift]
theorem lift_seq (f : Mor X Y) (g : Mor Y Z) :
    x.lift z (f ≫ₐ g) = x.lift y f ≫ₐ y.lift z g := by
  simp only [lift, AF.map_seq, Mor.seq_assoc, raₐ% IsoA.hom_inv]

@[simp] theorem lift_zero : x.lift y 0 = 0 := by simp [lift]
@[simp] theorem lift_add (f g : Mor X Y) :
    x.lift y (f + g) = x.lift y f + x.lift y g := by
  simp only [lift, AF.map_add, Mor.add_seq, Mor.seq_add]
@[simp] theorem lift_neg (f : Mor X Y) :
    x.lift y (-f) = -x.lift y f := by
  simp only [lift, AF.map_neg, Mor.neg_seq, Mor.seq_neg]

@[simp] theorem map_aid : x.map x (fun _ => aid _) = aid _ := rfl

theorem map_seq (f : ∀ i, Mor (X' i) (Y' i)) (g : ∀ i, Mor (Y' i) (Z' i)) :
    x.map z (fun i => f i ≫ₐ g i) = x.map y f ≫ₐ y.map z g :=
  (plan U H).map_seq x.obj y.obj z.obj f g

@[simp] theorem map_zero : x.map y (fun _ => 0) = 0 := (plan U H).map_zero ..

@[simp] theorem map_add (f g : ∀ i, Mor (X' i) (Y' i)) :
    x.map y (fun i => f i + g i) = x.map y f + x.map y g := (plan U H).map_add ..

@[simp] theorem map_neg (f : ∀ i, Mor (X' i) (Y' i)) :
    x.map y (fun i => -f i) = -x.map y f := (plan U H).map_neg ..

theorem rel_aid : x.Rel x (aid _) (fun _ => aid _) := by simp [Rel]

theorem rel_zero : x.Rel y 0 (fun _ => 0) := by simp [Rel]

theorem rel_iff (f : Mor X Y) (f' : ∀ i, Mor (X' i) (Y' i)) :
    x.Rel y f f' ↔ E.map f ≫ₐ y.iso.hom = x.iso.hom ≫ₐ x.map y f' := by
  unfold Rel lift
  rw [← x.iso.hom_isIso.cancel_left, raₐ% IsoA.hom_inv, eq_comm]

theorem sail_aid (f : Mor X Y) (f' : ∀ i, Mor (X' i) (Y' i)) :
    x.Sail y f (fun _ => aid _) f' ↔ x.Rel y f f' := by
  constructor
  · rintro ⟨-, h⟩
    simpa only [Rel, map_aid, Mor.aid_seq] using h.symm
  · intro h
    exact ⟨by rw [map_aid]; exact .aid _, by rw [map_aid, Mor.aid_seq, h]⟩

variable {x y z} {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)}

theorem Rel.seq {g : Mor Y Z} {g' : ∀ i, Mor (Y' i) (Z' i)}
    (hf : x.Rel y f f') (hg : y.Rel z g g') :
    x.Rel z (f ≫ₐ g) (fun i => f' i ≫ₐ g' i) := by
  rw [Rel, map_seq x y, lift_seq x y, hf, hg]

theorem Rel.add {g : Mor X Y} {g' : ∀ i, Mor (X' i) (Y' i)}
    (hf : x.Rel y f f') (hg : x.Rel y g g') :
    x.Rel y (f + g) (fun i => f' i + g' i) := by
  rw [Rel, map_add, lift_add, hf, hg]

theorem Rel.neg (hf : x.Rel y f f') :
    x.Rel y (-f) (fun i => -f' i) := by rw [Rel, map_neg, lift_neg, hf]

theorem Rel.inv {e : IsoA X Y} {e' : ∀ i, IsoA (X' i) (Y' i)}
    (he : x.Rel y e.hom (fun i => (e' i).hom)) :
    y.Rel x e.inv (fun i => (e' i).inv) := by
  have k : (y.lift x e.inv ≫ₐ x.lift y e.hom) = aid _ := by
    rw [← lift_seq, IsoA.inv_hom, lift_aid]
  rw [← he] at k
  rw [Rel]
  conv_lhs =>
    rw [← Mor.aid_seq (y.map x _), ← k, Mor.seq_assoc, ← map_seq]
    simp only [IsoA.hom_inv, map_aid, Mor.seq_aid]

theorem Rel.sail (hf : x.Rel y f f') :
    x.Sail y f (fun _ => aid _) f' := (sail_aid ..).mpr hf

theorem Sail.seq {g : Mor Y Z} {g' : ∀ i, Mor (Y' i) (Z' i)} {p}
    (hf : x.Sail y f p f') (hg : y.Rel z g g') :
    x.Sail z (f ≫ₐ g) p (fun i => f' i ≫ₐ g' i) := by
  refine ⟨hf.isIso, ?_⟩
  rw [lift_seq x y, ← Mor.seq_assoc, hf.eq, map_seq x y, hg]


variable (x)

/-- Changing representative along an isomorphism in the limit. -/
def onto {Y' : ∀ i, (H i).C} (ok : (plan U H).ok Y')
    (e : IsoA x.obj ((plan U H).obj Y' ok)) : Clasp E X Y' :=
  ⟨ok, x.iso.trans e⟩

@[ext] theorem ext (x₁ x₂ : Clasp E X X') (h : x₁.iso.hom = x₂.iso.hom) : x₁ = x₂ := by
  cases x₁ with | mk ok a =>
  cases x₂ with | mk _ b =>
  have e : a = b := IsoA.ext h
  cases e; rfl

theorem rel_aid_iff (x' : Clasp E X X') :
    x.Rel x' (aid _) (fun _ => aid _) ↔ x = x' := by
  constructor
  · rw [rel_iff]
    rw [AF.map_aid, Mor.aid_seq]
    change (_ = x.iso.hom ≫ₐ aid _) → _
    rw [Mor.seq_aid]
    exact fun h => ext _ _ h.symm
  · rintro rfl
    exact x.rel_aid

end Clasp
end OAI.NumberTheory.Langlands.LatticeModifications.Heart
