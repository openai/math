module

public import OAI.NumberTheory.Transcendence.DiffSh.Universal
public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import OAI.NumberTheory.Transcendence.Geo.Topos.Push

/-!
# Identification of our Kähler differential sheaf

After the established equivalence `Scheme.modEquivalence`, a Mathlib
presheaf derivation universal for maps to sheaves. (Not asserting
universality for presheaves.) Thus actual relative Kähler differentials.
-/

@[expose] public section
noncomputable section

namespace AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

variable {X S : Scheme.{0}} (f : X ⟶ S)

/-- Type of derivations for a Mathlib sheaf of modules. -/
abbrev RelDerivation (M : X.Modules) :=
  PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c

namespace RelDerivation

variable {f} {M N P : X.Modules}

def post (d : RelDerivation f M) (u : M ⟶ N) : RelDerivation f N :=
  d.postcomp u.val

lemma post_id (d : RelDerivation f M) : d.post (𝟙 _) = d := by ext; rfl

lemma post_comp (d : RelDerivation f M) (u : M ⟶ N) (v : N ⟶ P) :
    d.post (u ≫ v) = (d.post u).post v := by ext; rfl

/-- Universal property of Kähler differential sheaf. -/
def Universal (d : RelDerivation f M) : Prop :=
  ∀ N, Function.Bijective (d.post (N := N))

lemma universal_of_realized (d : RelDerivation f M)
    (h : ∀ N, Function.Bijective (d.post (N := X.modFunctor.obj N))) :
    d.Universal := by
  intro N
  let i : X.modFunctor.obj (X.modEquivalence.inverse.obj N) ≅ N := X.modEquivalence.counitIso.app N
  constructor
  · intro u v e
    rw [← cancel_mono i.inv]
    exact (h _).injective (by rw [post_comp, post_comp, e])
  · intro e
    obtain ⟨u, hu⟩ := (h _).surjective (e.post i.inv)
    exact ⟨u ≫ i.hom, by rw [post_comp, hu, ← post_comp, i.inv_hom_id, post_id]⟩

end RelDerivation

variable {f} {M N : ModSh.{0,0,0} X.𝒪} {P : PrelogSh X.𝒪} {Q : PrelogSh S.𝒪}
  {φ : Q.Map P f.map𝒪}

private abbrev ODer (φ : Q.Map P f.map𝒪) (N : ModSh X.𝒪) :=
  (DiffSh.rel φ).OrdinaryDerivation N

private abbrev dApp (δ : ODer φ N) (U : X.Opens) (a : Γ(X,U)) : N.Sec U :=
  δ.dx.comp (X.secEquiv U a)

private def toRel (δ : ODer φ N) : RelDerivation f (X.modFunctor.obj N) where
  d {U} := AddMonoidHom.mk' (dApp δ U.unop) (by
    intro a b
    unfold dApp
    refine (congrArg δ.dx.comp (map_add (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).add _ _))
  d_mul {U} a b := by
    change dApp δ U.unop (a*b) =
      (X.secEquiv U.unop a) • (dApp δ U.unop b) + (X.secEquiv U.unop b) • (dApp δ U.unop a)
    unfold dApp
    refine (congrArg δ.dx.comp (map_mul (X.secEquiv U.unop) a b)).trans ?_
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).mul _ _)
  d_map i x := congrArg δ.dx.comp (X.secEquiv_res i.unop x)
  d_app {V} a := by
    change δ.dx.comp (X.secEquiv (f ⁻¹ᵁ V.unop) (f.app V.unop a)) = 0
    rw [f.secEquiv_app]
    exact Sheets.Hom.ext (funext fun p => funext fun _ => (δ.spec p).const ⟨_,rfl⟩)

open Opposite

private def onApp (d : RelDerivation f (X.modFunctor.obj N)) (U : X.Opens) :
    Γ(X,U) →+ N.Sec U :=
  d.d (X := op U)

private lemma onApp_map (d : RelDerivation f (X.modFunctor.obj N)) {U V : X.Opens}
    (i : V ⟶ U) (a) :
    onApp d V (X.presheaf.map i.op a) = Sheets.Hom.res (onApp d U a) i :=
  d.d_map i.op a

private lemma toRel_bijective (φ : Q.Map P f.map𝒪) :
    Function.Bijective (fun δ : ODer φ N => toRel δ) := by
  constructor
  · intro δ ε e
    ext p a
    obtain ⟨U,x,s,rfl⟩ := X.𝒪.sheets.exists_sec a
    obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
    exact congrArg (fun d => (onApp d U a).app p x) e
  · intro d
    let g : X.𝒪.sheets.Hom N.sheets :=
      Sheets.ofCharts (fun U s => onApp d U ((X.secEquiv U).symm s)) (by
        intro U V i s
        exact (congrArg (onApp d V) ((X.secEquiv V).symm_apply_eq.mpr (by
          rw [X.secEquiv_res, RingEquiv.apply_symm_apply]))).trans (onApp_map d i _))
    have h (U : X.Opens) (a) :
        g.comp (X.secEquiv U a) = onApp d U a :=
      (Sheets.ofCharts_comp _ _ _).trans (congrArg (onApp d U) ((X.secEquiv U).symm_apply_apply a))
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro p
      constructor
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e := h U (a + b)
        rw [map_add, map_add, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e : g.comp (X.secEquiv U (a*b)) = (X.secEquiv U a) • onApp d U b +
            (X.secEquiv U b) • onApp d U a :=
          (h U (a*b)).trans (d.d_mul (X := op U) a b)
        rw [map_mul, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · rintro _ ⟨x,rfl⟩
        obtain ⟨V,v,s,rfl⟩ := S.𝒪.sheets.exists_sec x
        obtain ⟨a,rfl⟩ := (S.secEquiv V).surjective s
        have e : g.comp (X.secEquiv (f ⁻¹ᵁ V) (f.app V a)) = 0 :=
          (h _ _).trans (d.d_app (X := op V) a)
        rw [f.secEquiv_app] at e
        exact congrArg (fun s => s.app p v) e
      · exact False.elim
    · ext U a; exact h _ _

@[no_expose] def relativeDx (φ : Q.Map P f.map𝒪) :
    RelDerivation f (X.modFunctor.obj (DiffSh.rel φ).omega) :=
  toRel (DiffSh.rel φ).derivation.ordinary

lemma relativeDx_germ (φ : Q.Map P f.map𝒪) (U : X.Opens) (a : Γ(X,U)) (p : X) (hp : p ∈ U) :
    X.modSec _ U ((relativeDx φ).d (X := op U) a) p ⟨hp⟩ =
      ((DiffSh.rel φ).stalk p).dx (X.secEquiv U a p ⟨hp⟩) := by rfl

theorem relativeDx_universal (h : φ.IsStrict) : (relativeDx φ).Universal := by
  refine (relativeDx φ).universal_of_realized (fun N => ?_)
  have hb : Function.Bijective
      (fun u : (DiffSh.rel φ).omega.Hom N => (relativeDx φ).post (X.modFunctor.map u)) :=
    (toRel_bijective φ).comp (DiffSh.ordinary_universal h _)
  exact (Function.Bijective.of_comp_iff _
    ⟨X.modFunctor.map_injective, X.modFunctor.map_surjective⟩).mp hb

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory
open scoped RingSh.Realization

variable {S : LogSch} (A : LogFam S)

/-- Derivation on a log scheme family, into our differential sheaf
transported to Mathlib modules. -/
abbrev kahlerD : Scheme.RelDerivation A.π.hom (A.X.modFunctor.obj A.diff.omega) :=
  Scheme.relativeDx A.π.log

/-- For a strict family, the differential sheaf is the relative
Kähler differential sheaf. -/
theorem kahlerD_universal (h : A.π.IsStrict) : A.kahlerD.Universal :=
  Scheme.relativeDx_universal h

end OAI.NumberTheory.Transcendence.LogFam
