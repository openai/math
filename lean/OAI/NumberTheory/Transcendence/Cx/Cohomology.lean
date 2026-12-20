module

public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Cochain
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Cohomology comparison for Cx

Compatibility of the equivalence `Cx.cochainEquiv` with Mathlib
homology and quasi-isomorphisms in both directions.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence.Cx

open CategoryTheory Limits HomologicalComplex

def HFunctor (i : ℤ) : Cx.{u} ⥤ AddCommGrpCat where
  obj X := X.H i
  map f := abHom (f.H i)
  map_id X := by ext; simp
  map_comp _ _ := by ext; simp

variable {i j : ℤ}

namespace Bridge

variable (K L : CochainComplex AddCommGrpCat.{u} ℤ)

lemma cycle (x : K.cycles i) : (ofCochain.obj K).Cycle (K.iCycles i x) :=
  ConcreteCategory.congr_hom (K.iCycles_d i _) x

def clMap (i) : K.cycles i ⟶ (ofCochain.obj K).H i :=
  abHom {
    toFun x := (ofCochain.obj K).cl (K.iCycles i x)
    map_zero' := by simp
    map_add' x y := (congrArg (ofCochain.obj K).cl (map_add _ _ _)).trans
      (cl_add (cycle K x) (cycle K y)) }

lemma clMap_toCycles (h : i+1=j) : K.toCycles i j ≫ clMap K j = 0 := by
  ext x
  have e : K.iCycles j (K.toCycles i j x) = (ofCochain.obj K).d h x :=
    ConcreteCategory.congr_hom (K.toCycles_i i j) x
  exact (congrArg (ofCochain.obj K).cl e).trans (cl_d _ _)

lemma exists_map (i) :
    ∃ f : K.homology i ⟶ (ofCochain.obj K).H i,
      K.homologyπ i ≫ f = clMap K i := by
  let j := i-1
  have h : j+1=i := sub_add_cancel _ _
  obtain ⟨f,hf⟩ := CokernelCofork.IsColimit.desc'
    (K.homologyIsCokernel j i ((ComplexShape.up ℤ).prev_eq' h))
    (clMap K i) (clMap_toCycles K h)
  exact ⟨f,hf⟩

def map (i) : K.homology i ⟶ (ofCochain.obj K).H i :=
  (exists_map K i).choose

lemma map_π (x : K.cycles i) :
    map K i (K.homologyπ i x) = (ofCochain.obj K).cl (K.iCycles i x) :=
  ConcreteCategory.congr_hom (exists_map K i).choose_spec x

lemma i_range {x : K.X i} (hx : (ofCochain.obj K).Cycle x) :
    ∃ y : K.cycles i, K.iCycles i y = x := by
  let Z := (K.d i (i+1)).hom.ker
  let k : AddCommGrpCat.of Z ⟶ K.X i := abHom Z.subtype
  have h : k ≫ K.d i (i+1) = 0 := by
    ext z; exact z.property
  exact ⟨_, ConcreteCategory.congr_hom
    (K.liftCycles_i k (i+1) ((ComplexShape.up ℤ).next_eq' rfl) h) ⟨x,hx⟩⟩

lemma π_surjective : Function.Surjective (K.homologyπ i) :=
  (AddCommGrpCat.epi_iff_surjective _).mp inferInstance

instance (i) : IsIso (map K i) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u
    obtain ⟨x,rfl⟩ := π_surjective K u
    rw [map_π, cl_eq_zero (cycle K x)]
    rintro ⟨y,hy⟩
    have e : K.toCycles (i-1) i y = x :=
      (AddCommGrpCat.mono_iff_injective (K.iCycles i)).mp inferInstance
        ((ConcreteCategory.congr_hom (K.toCycles_i (i-1) i) y).trans hy)
    rw [← e]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ _ _) y
  · intro u
    obtain ⟨x,hx,rfl⟩ := cl_surj u
    obtain ⟨y,rfl⟩ := i_range K hx
    exact ⟨_, map_π K y⟩

variable {K L}

lemma naturality (f : K ⟶ L) (u : K.homology i) :
    map L i (homologyMap f i u) = (ofCochain.map f).H i (map K i u) := by
  obtain ⟨x,rfl⟩ := π_surjective K u
  have e : homologyMap f i (K.homologyπ i x) = L.homologyπ i (cyclesMap f i x) :=
    ConcreteCategory.congr_hom (homologyπ_naturality f i) x
  rw [e, map_π, map_π, Hom.H_cl _ (cycle K x)]
  exact congrArg _ (ConcreteCategory.congr_hom (cyclesMap_i f i) x)

variable (K)

def iso (i) : K.homology i ≅ (ofCochain.obj K).H i :=
  asIso (map K i)

end Bridge

def homologyIso (i : ℤ) :
    homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) i ≅ ofCochain.{u} ⋙ HFunctor i :=
  NatIso.ofComponents (fun K => Bridge.iso K i)
    (fun f => by ext; exact Bridge.naturality f _)

def toHomologyIso (i : ℤ) :
    toCochain.{u} ⋙ homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) i ≅ HFunctor i :=
  Functor.isoWhiskerLeft _ (homologyIso i) ≪≫
    (Functor.associator toCochain ofCochain _).symm ≪≫
    Functor.isoWhiskerRight cochainEquiv.unitIso.symm _ ≪≫ Functor.leftUnitor _

lemma qiso_iff_HFunctor {X Y : Cx.{u}} (f : X ⟶ Y) :
    f.Qiso ↔ ∀ i, IsIso ((HFunctor i).map f) :=
  forall_congr' fun _ => (ConcreteCategory.isIso_iff_bijective _).symm

lemma qiso_ofCochain_iff {K L : CochainComplex AddCommGrpCat.{u} ℤ} (f : K ⟶ L) :
    (ofCochain.map f).Qiso ↔ QuasiIso f := by
  rw [qiso_iff_HFunctor, quasiIso_iff]
  symm
  exact forall_congr' fun i => (quasiIsoAt_iff_isIso_homologyMap f i).trans
    (NatIso.isIso_map_iff (homologyIso i) f)

lemma qiso_toCochain_iff {X Y : Cx.{u}} (f : X ⟶ Y) :
    QuasiIso (toCochain.map f) ↔ f.Qiso := by
  rw [quasiIso_iff, qiso_iff_HFunctor]
  exact forall_congr' fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).trans
    (NatIso.isIso_map_iff (toHomologyIso i) f)

end OAI.NumberTheory.Transcendence.Cx
