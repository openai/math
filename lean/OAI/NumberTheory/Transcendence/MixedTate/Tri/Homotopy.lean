module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Cochain

/-!
# Triangulated category of presheaf complexes

We use Mathlib's homotopy category and triangulated structure directly.
`Cx.ho` is the quotient functor from `Cx`-diagrams.
We prove that our concrete cones give distinguished triangles, with the
connecting arrow **minus** our projection. Also that the quotient is
exactly by homotopy.

These facts do not require a site.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

open CategoryTheory Limits Pretriangulated

universe u

/-! ## General criterion to identify mapping cones in Mathlib -/

section
variable {C : Type*} [Category* C] [Preadditive C] {K L : CochainComplex C ℤ}
open CochainComplex

structure ComplexConeFrame (f : K ⟶ L) (M : CochainComplex C ℤ) where
  p (i : ℤ) : M.X i ⟶ K.X (i+1)
  q (i : ℤ) : M.X i ⟶ L.X i
  a (i : ℤ) : K.X (i+1) ⟶ M.X i
  b (i : ℤ) : L.X i ⟶ M.X i
  ap (i) : a i ≫ p i = 𝟙 _
  aq (i) : a i ≫ q i = 0
  bp (i) : b i ≫ p i = 0
  bq (i) : b i ≫ q i = 𝟙 _
  total (i) : p i ≫ a i + q i ≫ b i = 𝟙 _
  dp (i) : M.d i (i+1) ≫ p (i+1) = -(p i ≫ K.d (i+1) (i+1+1))
  dq (i) : M.d i (i+1) ≫ q (i+1) = p i ≫ f.f (i+1) + q i ≫ L.d i (i+1)

namespace ComplexConeFrame

variable {f : K ⟶ L} {M N : CochainComplex C ℤ}
  (F : ComplexConeFrame f M) (G : ComplexConeFrame f N)

open Preadditive

attribute [local simp] ap aq bp bq

lemma ext_to {i} {T : C} {r s : T ⟶ M.X i} (p : r ≫ F.p i = s ≫ F.p i)
    (q : r ≫ F.q i = s ≫ F.q i) : r = s := by
  rw [← Category.comp_id r, ← Category.comp_id s, ← F.total i, comp_add, comp_add]
  rw [reassoc_of% p, reassoc_of% q]

def degree (i) : M.X i ⟶ N.X i :=
  F.p i ≫ G.a i + F.q i ≫ G.b i

@[reassoc] lemma degree_p (i) : F.degree G i ≫ G.p i = F.p i := by simp [degree, add_comp]
@[reassoc] lemma degree_q (i) : F.degree G i ≫ G.q i = F.q i := by simp [degree, add_comp]

def iso : M ≅ N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i =>
      { hom := F.degree G i
        inv := G.degree F i
        hom_inv_id := F.ext_to (by simp [degree_p]) (by simp [degree_q])
        inv_hom_id := G.ext_to (by simp [degree_p]) (by simp [degree_q]) })
    (by
      rintro i j (h : i+1=j)
      subst j
      apply G.ext_to
      · simp [dp, degree_p, degree_p_assoc]
      · simp [dq, degree_q, comp_add, degree_p_assoc, degree_q_assoc])

variable [HasBinaryBiproducts C]
open CochainComplex.mappingCone

def standard (f : K ⟶ L) : ComplexConeFrame f (mappingCone f) where
  p i := (fst f).1.v i _ rfl
  q i := (snd f).v i i (add_zero _)
  a i := (inl f).v (i+1) i (by omega)
  b i := (inr f).f i
  ap i := inl_v_fst_v f (i+1) i rfl
  aq i := inl_v_snd_v ..
  bp i := inr_f_fst_v ..
  bq i := inr_f_snd_v ..
  total i := by apply mappingCone.ext_to f i (i+1) rfl <;> simp [add_comp]
  dp i := by simpa using d_fst_v f i (i+1) (i+1+1) rfl rfl
  dq i := d_snd_v f i (i+1) rfl

def coneIso : M ≅ mappingCone f := F.iso (standard f)

lemma coneIso_inr (ι : L ⟶ M) (h : ∀ i, ι.f i = F.b i) :
    ι ≫ F.coneIso.hom = inr f := by
  ext i
  change ι.f i ≫ F.degree (standard f) i = (standard f).b i
  rw [h]
  apply (standard f).ext_to <;> simp [degree_p, degree_q]

lemma triangle_mor₃_f (i) : (triangle f).mor₃.f i = -(standard f).p i := by
  apply mappingCone.ext_from f (i+1) i rfl
  · rw [inl_v_triangle_mor₃_f]
    change -(𝟙 (K.X (i+1))) = (standard f).a i ≫ (-(standard f).p i)
    simp
  · rw [inr_f_triangle_mor₃_f]
    change 0 = (standard f).b i ≫ (-(standard f).p i)
    simp

lemma coneIso_mor₃ (i) :
    F.coneIso.hom.f i ≫ (triangle f).mor₃.f i = - F.p i := by
  rw [triangle_mor₃_f]
  change F.degree (standard f) i ≫ (-(standard f).p i) = -F.p i
  rw [comp_neg, degree_p]

end ComplexConeFrame
end

/-! ## Applying the criterion -/

variable {D : Type*} [Category* D] {P Q : D ⥤ Cx.{u}}

namespace coneF
variable (f : P ⟶ Q)

/-- First and second projections, left injection in degree i.
Here named without changing the Cx ordering (first is the target).
`left` injects the shifted source as in Mathlib. -/
def first (i : ℤ) : degreeF (coneF f) i ⟶ degreeF Q i where
  app x := abHom (cone.fst (f := f.app x))
  naturality _ _ _ := rfl

def second (i : ℤ) : degreeF (coneF f) i ⟶ degreeF P (i+1) where
  app x := abHom (cone.snd (f := f.app x))
  naturality _ _ _ := rfl

def left (i : ℤ) : degreeF P (i+1) ⟶ degreeF (coneF f) i where
  app _ := abHom (AddMonoidHom.inr _ _)
  naturality a b u := by
    ext x
    change cone.mk (f := f.app b) 0 ((P.map u).f _ x) =
      ((coneF f).map u).f i (cone.mk 0 x)
    apply cone.ext <;> simp

@[simp] lemma first_app (i : ℤ) (x) : (first f i).app x = abHom (cone.fst (f := f.app x)) := rfl
@[simp] lemma second_app (i : ℤ) (x) : (second f i).app x = abHom (cone.snd (f := f.app x)) := rfl
lemma left_app_apply (i : ℤ) (x) (z) :
    (left f i).app x z = cone.mk (f := f.app x) 0 z := rfl

def coneFrame :
    ComplexConeFrame ((toCochainF D).map f) ((toCochainF D).obj (coneF f)) where
  p := second f
  q := first f
  a := left f
  b := ((toCochainF D).map (ι f)).f
  ap _ := rfl
  aq _ := rfl
  bp _ := rfl
  bq _ := rfl
  total i := by
    ext x z
    change (cone (f.app x)).E i at z
    change cone.mk (f := f.app x) 0 (cone.snd z) + cone.mk (cone.fst z) 0 = z
    ext <;> simp
  dp i := by
    ext x z
    simp [toCochainF_d_app_eq _ rfl]
  dq i := by
    ext x z
    simp [toCochainF_d_app_eq _ rfl]
    exact add_comm ..

end coneF

/-- The concrete cone compared with Mathlib's. -/
def toCochainFCone (f : P ⟶ Q) :
    (toCochainF D).obj (coneF f) ≅ CochainComplex.mappingCone ((toCochainF D).map f) :=
  (coneF.coneFrame f).coneIso

lemma toCochainFCone_ι (f : P ⟶ Q) :
    (toCochainF D).map (coneF.ι f) ≫ (toCochainFCone f).hom =
      CochainComplex.mappingCone.inr ((toCochainF D).map f) :=
  (coneF.coneFrame f).coneIso_inr _ (fun _ => rfl)

/-! ## Triangle compatibility -/

def coneTriangle (f : P ⟶ Q) : Triangle (D ⥤ Cx.{u}) :=
  Triangle.mk f (coneF.ι f) (-coneF.π f)

lemma toCochainFCone_mor₃ (f : P ⟶ Q) :
    (toCochainFCone f).hom ≫
      (CochainComplex.mappingCone.triangle ((toCochainF D).map f)).mor₃ =
      ((toCochainF D).mapTriangle.obj (coneTriangle f)).mor₃ := by
  apply HomologicalComplex.hom_ext
  intro i
  exact (coneF.coneFrame f).coneIso_mor₃ i

def toCochainF_triangle (f : P ⟶ Q) :
    (toCochainF D).mapTriangle.obj (coneTriangle f) ≅
      CochainComplex.mappingCone.triangle ((toCochainF D).map f) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (toCochainFCone f) rfl
    (toCochainFCone_ι f) (toCochainFCone_mor₃ f).symm

variable (D)

abbrev Ho :=
  HomotopyCategory (D ⥤ AddCommGrpCat.{u}) (ComplexShape.up ℤ)

def ho : (D ⥤ Cx.{u}) ⥤ Ho D :=
  toCochainF D ⋙ HomotopyCategory.quotient _ _

instance : (ho.{u} D).Additive := by unfold ho; infer_instance
instance : (ho.{u} D).CommShift ℤ := by unfold ho; infer_instance
instance : (ho.{u} D).Full := by unfold ho; infer_instance
instance : (ho.{u} D).EssSurj := by unfold ho; infer_instance

variable {D}

lemma ho_triangle (f : P ⟶ Q) :
    (ho D).mapTriangle.obj (coneTriangle f) ∈ distTriang (Ho D) :=
  isomorphic_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished ((toCochainF D).map f)) _
    (((toCochainF D).mapTriangleCompIso _).app (coneTriangle f) ≪≫
      (HomotopyCategory.quotient _ _).mapTriangle.mapIso (toCochainF_triangle f))

variable {R : D ⥤ Cx.{u}}

lemma ho_comp_zero_iff (f : P ⟶ Q) (g : Q ⟶ R) :
    (ho D).map (f ≫ g) = 0 ↔ ∃ k, coneF.ι f ≫ k = g := by
  have van : (ho D).map f ≫ (ho D).map (coneF.ι f) = 0 :=
    comp_distTriang_mor_zero₁₂ _ (ho_triangle f)
  constructor
  · intro h
    change (HomotopyCategory.quotient _ _).map ((toCochainF D).map (f ≫ g)) = 0 at h
    rw [Functor.map_comp, HomotopyCategory.quotient_map_eq_zero_iff] at h
    obtain ⟨h⟩ := h
    let desc : CochainComplex.mappingCone ((toCochainF D).map f) ⟶ (toCochainF D).obj R :=
      HomologicalComplex.homotopyCofiber.desc _ _ h
    obtain ⟨k,hk⟩ := (toCochainF D).map_surjective ((toCochainFCone f).hom ≫ desc)
    refine ⟨k,(toCochainF D).map_injective ?_⟩
    rw [Functor.map_comp, hk, ← Category.assoc, toCochainFCone_ι]
    exact HomologicalComplex.homotopyCofiber.inr_desc _ _ h
  · rintro ⟨k,rfl⟩
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, van, zero_comp]

lemma ho_map_zero_iff (f : P ⟶ Q) :
    (ho D).map f = 0 ↔ Nonempty (HomotopyF f 0) := by
  have h := ho_comp_zero_iff (𝟙 P) f
  rw [Category.id_comp] at h
  rw [h]
  constructor
  · rintro ⟨k,rfl⟩
    simpa using Nonempty.intro ((coneF.homotopy (𝟙 P)).post k)
  · rintro ⟨h⟩
    exact ⟨_, coneF.ι_desc f (h.congr (Category.id_comp f).symm rfl)⟩

lemma ho_map_eq_iff (f g : P ⟶ Q) :
    (ho D).map f = (ho D).map g ↔ Nonempty (HomotopyF f g) := by
  rw [← sub_eq_zero, ← Functor.map_sub, ho_map_zero_iff]
  constructor
  · rintro ⟨h⟩
    exact ⟨(h.add (.ofEq (rfl : g = g))).congr (by simp) (by simp)⟩
  · rintro ⟨h⟩
    exact ⟨(h.add (.ofEq (rfl : -g = -g))).congr (by rw [sub_eq_add_neg]) (by simp)⟩

lemma ho_comp_zero_iff' (f : P ⟶ Q) (g : Q ⟶ R) :
    (ho D).map (f ≫ g) = 0 ↔ ∃ k, k ≫ fiberF.π g = f := by
  rw [ho_map_zero_iff]
  constructor
  · rintro ⟨h⟩
    exact ⟨_, fiberF.lift_π f h⟩
  · rintro ⟨k,rfl⟩
    simpa using Nonempty.intro ((fiberF.homotopy g).pre k)

lemma ho_map_zero_iff_lift (f : P ⟶ Q) :
    (ho D).map f = 0 ↔ ∃ k, k ≫ fiberF.π (𝟙 Q) = f := by
  simpa using ho_comp_zero_iff' f (𝟙 Q)

/-! ## Coproducts -/

section
variable {I : Type*} {F : Discrete I ⥤ (D ⥤ Cx.{u})} {c : Cocone F} (hc : IsColimit c)


include hc

private lemma descDiscrete (k : ∀ i, F.obj i ⟶ R) : ∃ f : c.pt ⟶ R, ∀ i, c.ι.app i ≫ f = k i :=
  let d : Cocone F :=
    { pt := R
      ι :=
        { app := k
          naturality := by rintro ⟨_⟩ ⟨_⟩ ⟨⟨⟨rfl⟩⟩⟩; simp } }
  ⟨hc.desc d, hc.fac d⟩

private lemma zeroDiscrete (f : (ho D).obj c.pt ⟶ (ho D).obj Q)
    (h : ∀ i, (ho D).map (c.ι.app i) ≫ f = 0) : f = 0 := by
  obtain ⟨f,rfl⟩ := (ho D).map_surjective f
  simp only [← Functor.map_comp, ho_map_zero_iff_lift] at h
  choose k hk using h
  obtain ⟨g,hg⟩ := descDiscrete hc k
  rw [ho_map_zero_iff_lift]
  refine ⟨g,hc.hom_ext ?_⟩
  intro i; rw [← Category.assoc, hg, hk]


private lemma hoColim_aux (s : Cocone (F ⋙ ho D)) :
    ∃! f : (ho D).obj c.pt ⟶ s.pt,
      ∀ i, (ho D).map (c.ι.app i) ≫ f = s.ι.app i := by
  let e := ((ho D).objObjPreimageIso s.pt).symm
  choose k hk using fun i => (ho D).map_surjective (s.ι.app i ≫ e.hom)
  obtain ⟨g,hg⟩ := descDiscrete hc k
  refine ⟨(ho D).map g ≫ e.inv, ?_, ?_⟩
  · intro i
    rw [← Category.assoc, ← Functor.map_comp, hg, hk, Category.assoc,
      e.hom_inv_id]
    exact Category.comp_id _
  · intro f hf
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, e.inv_hom_id, Category.comp_id, ← sub_eq_zero]
    apply zeroDiscrete hc
    intro i
    rw [Preadditive.comp_sub, ← Category.assoc, hf, ← Functor.map_comp, hg, hk, sub_self]

end

instance (I : Type*) : PreservesColimitsOfShape (Discrete I) (ho.{u} D) where
  preservesColimit :=
    { preserves := fun hc => ⟨
        { desc := fun s => (hoColim_aux hc s).exists.choose
          fac := fun s => (hoColim_aux hc s).exists.choose_spec
          uniq := fun s _ h => (hoColim_aux hc s).unique h
            (hoColim_aux hc s).exists.choose_spec }⟩ }

lemma ho_triangle_iff (T : Triangle (Ho.{u} D)) :
    T ∈ distTriang (Ho D) ↔
      ∃ (P Q : D ⥤ Cx) (f : P ⟶ Q), Nonempty
        (T ≅ (ho D).mapTriangle.obj (coneTriangle f)) := by
  constructor
  · intro h
    let e := ((ho D).objObjPreimageIso T.obj₁).symm
    let g := ((ho D).objObjPreimageIso T.obj₂).symm
    obtain ⟨f,hf⟩ := (ho D).map_surjective (e.inv ≫ T.mor₁ ≫ g.hom)
    refine ⟨_,_,f,⟨isoTriangleOfIso₁₂ _ _ h (ho_triangle f) e g ?_⟩⟩
    change T.mor₁ ≫ g.hom = e.hom ≫ (ho D).map f
    rw [hf, Iso.hom_inv_id_assoc]
  · rintro ⟨P,Q,f,⟨e⟩⟩
    exact isomorphic_distinguished _ (ho_triangle f) T e

end OAI.NumberTheory.Transcendence.Cx
