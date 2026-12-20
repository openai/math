module

public import OAI.NumberTheory.Transcendence.ToposInterop.AcyclicAdjunction
public import OAI.NumberTheory.Transcendence.Cx.Cohomology

/-!
# Hypercohomology as morphisms in the derived category

Given `F` an additive covariant functor corepresented by M, suppose
the complex X computes RF. Then morphisms in the derived category

    M, placed in degree n → X

amount precisely to cohomology classes in F(X) in degree n.
Explicitly, the map sends a cycle to a morphism in the derived
category via the corresponding chain map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ToposInterop

open CategoryTheory DerivedCategory
open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]

abbrev pureAt (M : C) (n : ℤ) : CochainComplex C ℤ :=
  (single C (.up ℤ) n).obj M

abbrev pureIso (M : C) (n : ℤ) :
    (pureAt M n).X n ≅ M := singleObjXSelf ..

variable {X : CochainComplex C ℤ} {n : ℤ} {M : C}

def pureComponent (f : pureAt M n ⟶ X) :
    M ⟶ X.X n :=
  (pureIso M n).inv ≫ f.f n

lemma pureComponent_injective :
    Function.Injective (pureComponent : (pureAt M n ⟶ X) → _) :=
  fun _ _ h => from_single_hom_ext ((cancel_epi (pureIso M n).inv).mp h)

lemma pureComponent_d (f : pureAt M n ⟶ X) :
    pureComponent f ≫ X.d n (n+1) = 0 := by
  rw [pureComponent, Category.assoc, f.comm]
  simp [pureAt]

lemma pureComponent_range (x : M ⟶ X.X n) (h : x ≫ X.d n (n+1) = 0) :
    ∃ f : pureAt M n ⟶ X, pureComponent f = x := by
  have hz (k : ℤ) (hk : (ComplexShape.up ℤ).Rel n k) : x ≫ X.d n k = 0 := by
    obtain rfl : n + 1 = k := hk
    exact h
  refine ⟨mkHomFromSingle x hz, ?_⟩
  rw [pureComponent, mkHomFromSingle_f]
  exact (pureIso M n).inv_hom_id_assoc x

lemma pureComponent_add (f g : pureAt M n ⟶ X) :
    pureComponent (f + g) = pureComponent f + pureComponent g :=
  Preadditive.comp_add ..

lemma pureComponent_comp {Y : CochainComplex C ℤ} (f : pureAt M n ⟶ X) (g : X ⟶ Y) :
    pureComponent (f ≫ g) = pureComponent f ≫ g.f n :=
  (Category.assoc ..).symm

lemma homotopy_zero_iff (f : pureAt M n ⟶ X) :
    Nonempty (Homotopy f 0) ↔
      ∃ x : M ⟶ X.X (n-1), x ≫ X.d (n-1) n = pureComponent f := by
  have r : (ComplexShape.up ℤ).Rel (n-1) n := sub_add_cancel n _
  have r' : (ComplexShape.up ℤ).Rel n (n+1) := rfl
  constructor
  · rintro ⟨h⟩
    refine ⟨(pureIso M n).inv ≫ h.hom n (n-1), ?_⟩
    rw [pureComponent, h.comm n, dNext_eq _ r', prevD_eq _ r]
    simp [pureAt]
  · rintro ⟨x,e⟩
    let y := (pureIso M n).hom ≫ x
    obtain ⟨u, hu⟩ : ∃ u : ∀ i j, (pureAt M n).X i ⟶ X.X j, u n (n-1) = y :=
      ⟨Function.update 0 n (Function.update 0 (n-1) y), by simp⟩
    let v : ∀ i j, (ComplexShape.up ℤ).Rel j i → ((pureAt M n).X i ⟶ X.X j) :=
      fun i j _ => u i j
    have hv : v n (n-1) r = (pureIso M n).hom ≫ x := hu
    have eq : Homotopy.nullHomotopicMap' v = f := by
      apply pureComponent_injective
      rw [← e, pureComponent, Homotopy.nullHomotopicMap'_f r r', hv]
      simp [pureAt]
    exact ⟨eq ▸ Homotopy.nullHomotopy' v⟩

/-- A concrete complex P computing Hom(M,X). -/
structure Models (M : C) (X : CochainComplex C ℤ) (P : Cx) where
  sectionAt (i : ℤ) : (M ⟶ X.X i) ≃+ P.E i
  d {i j} (h : i+1=j) (f : M ⟶ X.X i) :
    sectionAt j (f ≫ X.d i j) = P.d h (sectionAt i f)

namespace Models

variable {P : Cx} (p : Models M X P)

def value (f : pureAt M n ⟶ X) : P.E n := p.sectionAt n (pureComponent f)

lemma cycle (f : pureAt M n ⟶ X) : P.Cycle (p.value f) := by
  unfold value Cx.Cycle
  rw [← p.d rfl, pureComponent_d, map_zero]

def clMap : (pureAt M n ⟶ X) →+ P.H n :=
  AddMonoidHom.mk' (fun f => P.cl (p.value f)) (fun f g => by
    rw [← Cx.cl_add (p.cycle f) (p.cycle g)]
    unfold value
    rw [pureComponent_add, map_add])

lemma clMap_apply (f : pureAt M n ⟶ X) :
    p.clMap f = P.cl (p.value f) := rfl

lemma surjective_clMap : Function.Surjective (p.clMap (n := n)) := by
  intro a
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj a
  obtain ⟨y,rfl⟩ := (p.sectionAt n).surjective x
  unfold Cx.Cycle at hx
  rw [← p.d rfl, map_eq_zero_iff _ (p.sectionAt _).injective] at hx
  obtain ⟨f,rfl⟩ := pureComponent_range y hx
  exact ⟨f,rfl⟩

lemma clMap_zero (f : pureAt M n ⟶ X) :
    p.clMap f = 0 ↔ Nonempty (Homotopy f 0) := by
  rw [clMap_apply, Cx.cl_eq_zero (p.cycle f), homotopy_zero_iff]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := (p.sectionAt _).surjective x
    rw [← p.d] at hx
    exact ⟨y,(p.sectionAt n).injective hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨p.sectionAt _ x, by rw [← p.d, hx]; rfl⟩

variable [HasDerivedCategory C]

def toD : P.H n →+ (Q.obj (pureAt M n) ⟶ Q.obj X) :=
  p.clMap.liftOfSurjective p.surjective_clMap ⟨Q.mapAddHom, by
    intro f hf
    obtain ⟨k⟩ := (p.clMap_zero f).mp hf
    change Q.map f = 0
    rw [Q_map_eq_of_homotopy _ k, Q.map_zero]⟩

lemma toD_clMap (f : pureAt M n ⟶ X) :
    p.toD (p.clMap f) = Q.map f := by
  unfold toD AddMonoidHom.liftOfSurjective
  rw [AddMonoidHom.liftOfRightInverse_comp_apply]; rfl

lemma toD_naturality {Y : CochainComplex C ℤ} {P' : Cx} (q : Models M Y P')
    (g : X ⟶ Y) (k : P ⟶ₖ P')
    (e : ∀ i (x : M ⟶ X.X i), q.sectionAt i (x ≫ g.f i) = k.f i (p.sectionAt i x))
    (a : P.H n) :
    q.toD (k.H n a) = p.toD a ≫ Q.map g := by
  obtain ⟨f,rfl⟩ := p.surjective_clMap a
  rw [p.toD_clMap, ← Q.map_comp, ← q.toD_clMap, clMap_apply, Cx.Hom.H_cl _ (p.cycle f), clMap_apply]
  unfold value
  rw [pureComponent_comp, e]

lemma bijective_toD_injective [X.IsKInjective] :
    Function.Bijective (p.toD (n := n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a h
    obtain ⟨f,rfl⟩ := p.surjective_clMap a
    rw [toD_clMap] at h
    exact (p.clMap_zero f).mpr (homotopy_of_Q_eq (h.trans (Q.map_zero ..).symm))
  · intro g; obtain ⟨f,rfl⟩ := Q_surjective g
    exact ⟨_,p.toD_clMap f⟩

lemma bijective_toD_of_quasiIso {Y : CochainComplex C ℤ} {P' : Cx} (q : Models M Y P')
    (g : X ⟶ Y) (hg : QuasiIso g) (k : P ⟶ₖ P') (hk : k.Qiso)
    (e : ∀ i (x : M ⟶ X.X i), q.sectionAt i (x ≫ g.f i) = k.f i (p.sectionAt i x))
    (h : Function.Bijective (q.toD (n := n))) :
    Function.Bijective (p.toD (n := n)) := by
  apply (Function.Bijective.of_comp_iff'
    ((Iso.refl _).homCongr (asIso (Q.map g))).bijective _).mp
  convert h.comp (hk n) using 1
  ext a
  simp only [Function.comp_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, asIso_hom]
  exact (p.toD_naturality q g k e a).symm

end Models

section Corep

variable {F : C ⥤ AddCommGrpCat} [F.Additive]
variable (r : (F ⋙ forget _).CorepresentableBy M)

def corepAdd (Y : C) : (M ⟶ Y) ≃+ F.obj Y where
  toEquiv := r.homEquiv
  map_add' f g := by
    have e (k : M ⟶ Y) : r.homEquiv k = F.map k (r.homEquiv (𝟙 _)) :=
      (congrArg r.homEquiv (Category.id_comp k).symm).trans (r.homEquiv_comp k _)
    change (r.homEquiv (f + g) : F.obj Y) = _
    erw [e, F.map_add]
    exact congrArg₂ (fun a b : F.obj Y => a+b) (e f).symm (e g).symm

def corepModels (X : CochainComplex C ℤ) :
    Models M X (Cx.ofCochain.obj ((onCx F).obj X)) where
  sectionAt i := corepAdd r (X.X i)
  d _ f := r.homEquiv_comp _ f

variable [HasDerivedCategory C]

lemma bijective_corep (h : Computes F X) :
    Function.Bijective ((corepModels r X).toD (n := n)) := by
  obtain ⟨I,j,⟨b,_⟩,inj,q,q'⟩ := h.witness
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I b
  exact Models.bijective_toD_of_quasiIso _ (corepModels r I) j q
    (Cx.ofCochain.map ((onCx F).map j)) ((Cx.qiso_ofCochain_iff _).mpr q')
    (fun i x => r.homEquiv_comp (j.f i) x)
    (Models.bijective_toD_injective _)

end Corep

namespace Models

variable {P : Cx} {P' : Cx} (p : Models M X P) (q : Models M X P')

def transition : P ⟶ₖ P' where
  f i := ((p.sectionAt i).symm.trans (q.sectionAt i)).toAddMonoidHom
  comm {i j} h x := by
    obtain ⟨f,rfl⟩ := (p.sectionAt i).surjective x
    rw [← p.d]
    simp [q.d h]

/-- If X computes a functor corepresented by M, then for **any** complex
of abelian groups P modelling Hom(M,X), the comparison with morphisms
in the derived category is an isomorphism. -/
theorem bijective_toD [HasDerivedCategory C]
    {F : C ⥤ AddCommGrpCat} [F.Additive]
    (r : (F ⋙ forget _).CorepresentableBy M)
    (h : Computes F X) :
    Function.Bijective (p.toD (n := n)) :=
  p.bijective_toD_of_quasiIso (corepModels r X) (𝟙 X) (by infer_instance)
    (p.transition (corepModels r X))
    (Cx.Hom.qiso_of_bijective _ (fun i =>
      (((p.sectionAt i).symm.trans ((corepModels r X).sectionAt i))).bijective))
    (by intro i x; simp [transition])
    (bijective_corep r h)

end Models

lemma pureComponent_precomp {M' : C} (x : M' ⟶ M) (f : pureAt M n ⟶ X) :
    pureComponent ((single C (.up ℤ) n).map x ≫ f) = x ≫ pureComponent f := by
  simp [pureComponent, single_map_f_self, pureIso]

lemma Models.toD_precomp [HasDerivedCategory C]
    {M' : C} {P : Cx} {P' : Cx} (p : Models M X P) (q : Models M' X P')
    (g : M' ⟶ M) (k : P ⟶ₖ P')
    (e : ∀ i (x : M ⟶ X.X i), q.sectionAt i (g ≫ x) = k.f i (p.sectionAt i x))
    (a : P.H n) :
    q.toD (k.H n a) = Q.map ((single C (.up ℤ) n).map g) ≫ p.toD a := by
  obtain ⟨f,rfl⟩ := p.surjective_clMap a
  rw [p.toD_clMap, ← Q.map_comp, ← q.toD_clMap, clMap_apply, Cx.Hom.H_cl _ (p.cycle f), clMap_apply]
  unfold value
  rw [pureComponent_precomp, e]

end OAI.NumberTheory.Transcendence.ToposInterop
