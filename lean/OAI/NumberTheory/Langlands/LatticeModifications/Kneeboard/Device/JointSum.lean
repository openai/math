module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device.Joint
public import OAI.NumberTheory.Langlands.DG.DGCat.Biprod

/-!
# Coproducts of cells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device

open _root_.CategoryTheory Limits DG DGCat


attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

variable {E : DGCat.{0}} [Stable E] {D : Device E} (x y z : D.Cell)

abbrev Cell.pair : D.Cell where
  X := x.X ⊞ y.X
  slide := D.L.h.mapBiprod _ _ ≪≫ biprod.mapIso x.slide y.slide ≪≫ (D.R.h.mapBiprod _ _).symm

lemma pair_slide :
    (x.pair y).slide.hom =
      (D.L.h.map biprod.fst ≫ x.slide.hom ≫ D.R.h.map biprod.inl) +
      (D.L.h.map biprod.snd ≫ y.slide.hom ≫ D.R.h.map biprod.inr) := by
  simp only [Cell.pair, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom,
    Functor.mapBiprod_hom, Functor.mapBiprod_inv]
  rw [biprod.lift_eq]
  simp [Preadditive.add_comp]

lemma joint_inl : Joint x (x.pair y) biprod.inl := by
  rw [Joint, pair_slide, Preadditive.comp_add,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp

lemma joint_fst : Joint (x.pair y) x biprod.fst := by
  rw [Joint, pair_slide, Preadditive.add_comp]
  simp [← Functor.map_comp]

lemma joint_inr : Joint y (x.pair y) biprod.inr := by
  rw [Joint, pair_slide, Preadditive.comp_add,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp

lemma joint_snd : Joint (x.pair y) y biprod.snd := by
  rw [Joint, pair_slide, Preadditive.add_comp]
  simp [← Functor.map_comp]

variable {x y z}

lemma Joint.desc {f : x.X ⟶ z.X} {g : y.X ⟶ z.X}
    (hf : Joint x z f) (hg : Joint y z g) :
    Joint (x.pair y) z (biprod.desc f g) := by
  rw [biprod.desc_eq]
  exact ((joint_fst x y).comp hf).add ((joint_snd x y).comp hg)

lemma Joint.lift {f : z.X ⟶ x.X} {g : z.X ⟶ y.X}
    (hf : Joint z x f) (hg : Joint z y g) :
    Joint z (x.pair y) (biprod.lift f g) := by
  rw [biprod.lift_eq]
  exact (hf.comp (joint_inl x y)).add (hg.comp (joint_inr x y))

lemma Joint.map {x' y' : D.Cell} {f : x.X ⟶ x'.X} {g : y.X ⟶ y'.X}
    (hf : Joint x x' f) (hg : Joint y y' g) :
    Joint (x.pair y) (x'.pair y') (biprod.map f g) := by
  have h : biprod.map f g = biprod.lift (biprod.fst ≫ f) (biprod.snd ≫ g) := by
    ext <;> simp
  rw [h]
  exact ((joint_fst x y).comp hf).lift ((joint_snd x y).comp hg)

lemma Like.pair {x' y' : D.Cell} (h : Like x x') (h' : Like y y') :
    Like (x.pair y) (x'.pair y') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨i, hi⟩ := h'
  exact ⟨biprod.mapIso e i, he.map hi⟩

variable (x y z)

lemma Like.comm : Like (x.pair y) (y.pair x) :=
  ⟨biprod.braiding _ _, (joint_snd x y).lift (joint_fst x y)⟩

lemma Like.assoc : Like ((x.pair y).pair z) (x.pair (y.pair z)) :=
  ⟨biprod.associator _ _ _,
    ((joint_fst _ z).comp (joint_fst x y)).lift
      (((joint_fst _ z).comp (joint_snd x y)).lift (joint_snd _ z))⟩

lemma Like.post_pair (n : ℤ) : Like ((x.pair y).post n) ((x.post n).pair (y.post n)) := by
  refine ⟨(E.shiftF n).h.mapBiprod x.X y.X, ?_⟩
  rw [Functor.mapBiprod_hom]
  exact ((joint_fst x y).post n).lift ((joint_snd x y).post n)

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
