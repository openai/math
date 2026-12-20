module

public import OAI.NumberTheory.Transcendence.ToposInterop.Complexes
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cohomology

/-!
# Cohomology sheaf comparison

We work on stalks using exactness; specifically both
terms-cycles and cycles-cohomology sequences are exact
on stalks as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Limits HomologicalComplex
open scoped ToposInterop

universe u v

variable {S : Site.{u}}

namespace AbSh

variable {A B C : AbSh.{u,v} S}

lemma exact_iff (K : ShortComplex (AbSh S)) :
    K.Exact ↔ ∀ p y, K.g.app p y = 0 → ∃ x, K.f.app p x = y :=
  ((jointIso_stalkFunctor S).exact_iff _).trans (forall_congr' fun _ => ShortComplex.ab_exact_iff _)

lemma epi_iff (f : A ⟶ B) :
    Epi f ↔ ∀ p, Function.Surjective (f.app p) := by
  refine ⟨fun _ p => (AddCommGrpCat.epi_iff_surjective
    ((stalkFunctor p).map f)).mp (by infer_instance),
    fun h => ⟨fun {X} {g k} e => ?_⟩⟩
  refine Hom.ext (funext fun p => AddMonoidHom.ext fun y => ?_)
  obtain ⟨x,rfl⟩ := h p y
  exact congrArg (fun a : A ⟶ X => a.app p x) e

lemma mono_iff (f : A ⟶ B) :
    Mono f ↔ ∀ p, Function.Injective (f.app p) :=
  ⟨fun _ p => (AddCommGrpCat.mono_iff_injective ((stalkFunctor p).map f)).mp (by infer_instance),
   fun h => ⟨fun {X} {_ _} e => Hom.ext (funext fun p => AddMonoidHom.ext fun x =>
     h p (congrArg (fun a : X ⟶ B => a.app p x) e))⟩⟩

end AbSh

namespace CxSh

variable (A : CxSh.{u,v} S) (i : ℤ)

lemma cycle_i (p : S.pt) (x) :
    (A.stalk p).Cycle ((A.complex.iCycles i).app p x) := by
  have e := A.complex.iCycles_d i (i+1)
  rw [complex_d _ rfl] at e
  exact congrArg (fun f => f.app p x) e

def cyclesComparison : A.complex.cycles i ⟶ A.cycles i where
  app p := ((A.complex.iCycles i).app p).codRestrict _ (A.cycle_i i p)
  map _ _ h := (A.complex.iCycles i).map h

lemma cyclesComparison_val :
    A.cyclesComparison i ≫ A.cyclesVal i = A.complex.iCycles i := rfl

instance : IsIso (A.cyclesComparison i) := by
  have : Mono (A.cyclesComparison i) :=
    mono_of_mono_fac (A.cyclesComparison_val i)
  have : Epi (A.cyclesComparison i) := by
    rw [AbSh.epi_iff]
    intro p y
    have h := ShortComplex.exact_of_f_is_kernel
      (.mk _ _ (A.complex.iCycles_d i (i+1)))
      (A.complex.cyclesIsKernel i _ ((ComplexShape.up ℤ).next_eq' rfl))
    have e : (A.complex.d i (i+1)).app p y.val = 0 := by
      rw [complex_d _ rfl]; exact y.prop
    obtain ⟨x,hx⟩ := (AbSh.exact_iff _).mp h p _ e
    exact ⟨x,Subtype.ext hx⟩
  exact isIso_of_mono_of_epi _

def πH : A.complex.cycles i ⟶ A.H i :=
  A.cyclesComparison i ≫ A.cyclesCl i

lemma πH_apply (p : S.pt) (x) :
    (A.πH i).app p x = (A.stalk p).cl ((A.complex.iCycles i).app p x) :=
  A.cyclesCl_apply i p _

lemma i_toCycles (p : S.pt) (x) :
    (A.complex.iCycles i).app p ((A.complex.toCycles (i-1) i).app p x) =
      (A.stalk p).d (sub_add_cancel i 1) x :=
  congrArg (fun f => f.app p x)
    ((A.complex.toCycles_i _ _).trans (A.complex_d (sub_add_cancel i 1)))

lemma toCycles_πH :
    A.complex.toCycles (i-1) i ≫ A.πH i = 0 := by
  refine AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x => ?_)
  change (A.πH i).app p ((A.complex.toCycles (i-1) i).app p x) = 0
  rw [πH_apply, i_toCycles, Cx.cl_d]

def πHIsCokernel : IsColimit (CokernelCofork.ofπ _ (A.toCycles_πH i)) := by
  let K : ShortComplex (AbSh S) := .mk _ _ (A.toCycles_πH i)
  have : Epi K.g :=
    have : Epi (A.cyclesCl i : A.cycles i ⟶ _) :=
      (AbSh.epi_iff _).mpr (A.cyclesCl_surjective i)
    epi_comp (A.cyclesComparison i) (A.cyclesCl i)
  have h : K.Exact := by
    rw [AbSh.exact_iff]
    intro p x e
    change (A.πH i).app p x = 0 at e
    rw [πH_apply, Cx.cl_eq_zero (A.cycle_i i p x)] at e
    obtain ⟨y,hy⟩ := e
    exact ⟨y,(AbSh.mono_iff (A.complex.iCycles i)).mp inferInstance p
      ((A.i_toCycles i p y).trans hy)⟩
  exact h.gIsCokernel

def isoHomology :
    A.complex.homology i ≅ A.H i :=
  (A.complex.homologyIsCokernel _ i ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel i 1))).coconePointUniqueUpToIso
    (A.πHIsCokernel i)

lemma π_isoHomology :
    A.complex.homologyπ i ≫ (A.isoHomology i).hom = A.πH i :=
  (A.complex.homologyIsCokernel _ i
    ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel i 1))).comp_coconePointUniqueUpToIso_hom
    (A.πHIsCokernel i) WalkingParallelPair.one

variable {A} {B : CxSh.{u,v} S}

lemma πH_naturality (f : A.Hom B) :
    A.πH i ≫ f.H i = cyclesMap f.complex i ≫ B.πH i := by
  refine AbSh.Hom.ext (funext fun p => AddMonoidHom.ext fun x => ?_)
  change (f.app p).H i ((A.πH i).app p x) = (B.πH i).app p _
  rw [πH_apply, πH_apply, Cx.Hom.H_cl _ (A.cycle_i i p x)]
  exact congrArg _ (congrArg (fun g => g.app p x) (cyclesMap_i f.complex i).symm)

lemma isoHomology_naturality (f : A.Hom B) :
    homologyMap f.complex i ≫ (B.isoHomology i).hom = (A.isoHomology i).hom ≫ f.H i := by
  rw [← cancel_epi (A.complex.homologyπ i)]
  rw [homologyπ_naturality_assoc, π_isoHomology,
    ← Category.assoc, π_isoHomology, πH_naturality]

@[implicit_reducible]
def HFunctor (S : Site.{u}) (i : ℤ) : CxSh.{u,v} S ⥤ AbSh S where
  obj X := X.H i
  map f := f.H i
  map_id _ := Hom.id_H i
  map_comp _ _ := Hom.comp_H ..

def homologyNatIso :
    toComplex.{u,v} S ⋙ homologyFunctor _ _ i ≅ HFunctor S i :=
  NatIso.ofComponents (fun X => X.isoHomology i) (fun f => isoHomology_naturality i f)

def modelHomologyNatIso {J : GrothendieckTopology S.Obj} (h : S.topology = J) :
    toModel.{u,v} h ⋙ homologyFunctor _ _ i ≅ HFunctor S i ⋙ S.abFunctor h :=
  have e : toModel h ⋙ homologyFunctor _ _ i ≅
      (toComplex S ⋙ homologyFunctor _ _ i) ⋙ Site.abFunctor.{u,v} S h :=
    Functor.isoWhiskerLeft (toComplex S ⋙ shortComplexFunctor _ (ComplexShape.up ℤ) i)
      (ShortComplex.homologyFunctorIso (S.abFunctor h))
  e ≪≫ Functor.isoWhiskerRight (homologyNatIso i) _

end CxSh
end OAI.NumberTheory.Transcendence
