module

public import Mathlib.CategoryTheory.Triangulated.Yoneda

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Projection
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Probe

/-!
# Cohomology with coefficients

The LES on shifted Hom(X,πP) obtained from the cone triangle,
for short exact sequences of presheaf complexes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OAI.NumberTheory.Transcendence.DA

open Cx MixedTate.DAK

/-- Shifted projection: we choose shifts before Verdier quotient. -/
abbrev proj (k : Type) [Field k] (i : ℤ) : PSh k ⥤ DA k :=
  K k ⋙ shiftFunctor _ i ⋙ L k

variable {k : Type} [Field k] {P Q R P' Q' R' : PSh k}


variable (i : ℤ)

def projToShift (P : PSh k) : (proj k i).obj P ≅ ((π k).obj P)⟦i⟧ :=
  ((L k).commShiftIso i).app ((K k).obj P)

lemma projToShift_nat (f : P ⟶ Q) :
    (proj k i).map f ≫ (projToShift i Q).hom =
      (projToShift i P).hom ≫ ((π k).map f)⟦i⟧' :=
  (L k).commShiftIso_hom_naturality ((K k).map f) i

lemma iso_proj (f : P ⟶ Q) (h : IsIso ((π k).map f)) :
    IsIso ((proj k i).map f) := by
  rw [← isIso_comp_right_iff _ (projToShift i Q).hom, projToShift_nat]
  infer_instance

variable {i} {j : ℤ}
variable {f : P ⟶ Q} {g : Q ⟶ R}

def fromCone (s : ExactRows f g) : coneF f ⟶ R where
  app X := (s X).fromCone
  naturality X Y u := by
    ext n x
    simp
    exact congrArg (fun u => Cx.Hom.f u n (cone.fst x)) (g.naturality u)

variable {f' : P' ⟶ Q'} {g' : Q' ⟶ R'}

lemma ι_fromCone (s : ExactRows f g) : coneF.ι f ≫ fromCone s = g :=
  NatTrans.ext (funext fun X => (s X).fromCone_ι)

lemma fromCone_nat (s : ExactRows f g) (s' : ExactRows f' g')
    (a : P ⟶ P') (b : Q ⟶ Q') (c : R ⟶ R')
    (h : a ≫ f' = f ≫ b) (h' : g ≫ c = b ≫ g') :
    fromCone s ≫ c = coneF.map a b h ≫ fromCone s' := by
  ext X n x
  simp [fromCone]
  exact congrArg (fun u => (u.app X).f n (cone.fst x)) h'

namespace TestCoh

abbrev H (A : DA k) (P : PSh k) (i : ℤ) := A ⟶ (proj k i).obj P

variable (A : DA k)

def map (f : P ⟶ Q) (i : ℤ) : H A P i →+ H A Q i :=
  AddMonoidHom.mk' (· ≫ (proj k i).map f) (fun _ _ => Preadditive.add_comp ..)

lemma map_def (f : P ⟶ Q) (x : H A P i) : map A f i x = x ≫ (proj k i).map f := rfl

lemma map_comp (f : P ⟶ Q) (g : Q ⟶ R) (x : H A P i) :
    map A (f ≫ g) i x = map A g i (map A f i x) := by
  rw [map_def, map_def, map_def, Functor.map_comp, Category.assoc]

lemma bijective_qiso (f : P ⟶ Q) (h : ∀ X, (f.app X).Qiso) (i : ℤ) :
    Function.Bijective (map A f i) := by
  have := iso_proj i f (iso_π_qiso _ h)
  exact ⟨fun _ _ e => (cancel_mono ((proj k i).map f)).mp e,
    fun x => ⟨x ≫ inv ((proj k i).map f), by rw [map_def]; simp⟩⟩

abbrev functor := L k ⋙ preadditiveCoyoneda.obj (Opposite.op A)

attribute [local instance high] CategoryTheory.Functor.ShiftSequence.tautological

def δcone (f : P ⟶ Q) ⦃i j : ℤ⦄ (h : i + 1 = j) :
    H A (coneF f) i →+ H A P j :=
  ((functor A).homologySequenceδ ((K k).mapTriangle.obj (coneTriangle f)) i j h).hom

lemma les_cone (f : P ⟶ Q) :
    LES (map A f) (map A (coneF.ι f)) (δcone A f) where
  mid i := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((functor A).homologySequence_exact₂ _ (ho_triangle f) i)
  left i j h := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((functor A).homologySequence_exact₁ _ (ho_triangle f) i j h)
  right i j h := (ShortComplex.ab_exact_iff_function_exact _).mp
    ((functor A).homologySequence_exact₃ _ (ho_triangle f) i j h)

lemma δcone_nat (a : P ⟶ P') (b : Q ⟶ Q') (w : a ≫ f' = f ≫ b)
    (h : i + 1 = j) (x : H A (coneF f) i) :
    δcone A f' h (map A (coneF.map a b w) i x) = map A a j (δcone A f h x) := by
  have t : (-coneF.π f) ≫ a⟦(1 : ℤ)⟧' = coneF.map a b w ≫ (-coneF.π f') := by
    rw [Preadditive.neg_comp, Preadditive.comp_neg, Probe.cone_map_π]
    rfl
  let φ := Triangle.homMk (coneTriangle f) (coneTriangle f') a b _
    w.symm (Probe.cone_ι_map a b w) t
  exact ConcreteCategory.congr_hom
    ((functor A).homologySequenceδ_naturality ((K k).mapTriangle.map φ) i j h) x

def quotientIso (s : ExactRows f g) (i : ℤ) : H A (coneF f) i ≃+ H A R i :=
  AddEquiv.ofBijective _ (bijective_qiso A (fromCone s) (fun X => (s X).qiso_fromCone) i)

def δ (s : ExactRows f g) ⦃i j : ℤ⦄ (h : i + 1 = j) : H A R i →+ H A P j :=
  (δcone A f h).comp (quotientIso A s i).symm.toAddMonoidHom

lemma δCone (s : ExactRows f g) (h : i + 1 = j) (x) :
    δ A s h (quotientIso A s i x) = δcone A f h x :=
  congrArg (δcone A f h) ((quotientIso A s i).symm_apply_apply x)

lemma quotient_ι (s : ExactRows f g) (x : H A Q i) :
    quotientIso A s i (map A (coneF.ι f) i x) = map A g i x := by
  change map A (fromCone s) i _ = _
  rw [← map_comp, ι_fromCone]

lemma les (s : ExactRows f g) : LES (map A f) (map A g) (δ A s) where
  mid i x := by rw [← quotient_ι A s, AddEquiv.map_eq_zero_iff, (les_cone A f).mid i x]
  left i j h x := by
    rw [(les_cone A f).left h x]
    constructor
    · rintro ⟨y,e⟩
      exact ⟨_, (δCone A s h y).trans e⟩
    · rintro ⟨z,e⟩
      obtain ⟨y,rfl⟩ := (quotientIso A s i).surjective z
      exact ⟨y, (δCone A s h y).symm.trans e⟩
  right i j h x := by
    obtain ⟨y,rfl⟩ := (quotientIso A s i).surjective x
    rw [δCone, (les_cone A f).right h y]
    exact exists_congr (fun z => by rw [← quotient_ι A s, AddEquiv.apply_eq_iff_eq])

lemma δ_nat (s : ExactRows f g) (s' : ExactRows f' g')
    (a : P ⟶ P') (b : Q ⟶ Q') (c : R ⟶ R')
    (w : f ≫ b = a ≫ f') (w' : g ≫ c = b ≫ g') (h : i + 1 = j) :
    (δ A s' h).comp (map A c i) = (map A a j).comp (δ A s h) := by
  ext x
  obtain ⟨y,rfl⟩ := (quotientIso A s i).surjective x
  have : map A c i (quotientIso A s i y) =
      quotientIso A s' i (map A (coneF.map a b w.symm) i y) := by
    change map A c i (map A (fromCone s) i y) = map A (fromCone s') i _
    rw [← map_comp, fromCone_nat s s' a b c w.symm w', map_comp]
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, this, δCone, δCone, δcone_nat]

end TestCoh
end OAI.NumberTheory.Transcendence.DA
