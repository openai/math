module

public import OAI.NumberTheory.Transcendence.ModSh.Comparison
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Identification of algebraic operations

On modules on a concrete site:

* Bilinear operations, multilinear operations (finite arity)
  and alternating operations are equivalently such operations
  on sections on charts.
* The tensor product represents bilinear operations on sections;
  the exterior power represents alternating operations on sections.
  So these are the ordinary tensor product and exterior power of
  module sheaves (`ModSh.tensorUniversal`, `ModSh.exteriorUniversal`).
* The tensor product is canonically the sheafification of Mathlib's
  tensor product of presheaves (`RingSh.Realization.tensorComparison`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v

variable {X : Site.{u}}

namespace ModSh

variable {R : RingSh X}

/-- Bilinear operations on sections. -/
@[ext]
structure SecPairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  app (U : X.Obj) : M.Sec U →ₗ[R.Sec U] N.Sec U →ₗ[R.Sec U] P.Sec U
  naturality {U V : X.Obj} (i : V ⟶ U) s t :
    app V (s.res i) (t.res i) = (app U s t).res i

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def Pairing.toSecPairing (f : M.Pairing N P) : M.SecPairing N P :=
  ⟨f.sec, fun _ _ _ => rfl⟩

lemma Pairing.bijective_toSecPairing :
    Function.Bijective (toSecPairing : M.Pairing N P → _) := by
  constructor
  · intro f g h
    ext p x y
    obtain ⟨U, i, s, t, rfl, rfl⟩ := M.sheets.exists_sec₂ N.sheets x y
    exact congrArg (fun a => a.app U s t p i) h
  · intro f
    obtain ⟨g, hg, eq⟩ := Sheets.exists_op (fun U s t => f.app U s t) (fun _ _ => f.naturality)
    refine ⟨⟨fun p => LinearMap.mk₂ (R p) (g p) ?_ ?_ ?_ ?_, hg⟩, ?_⟩
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s + t) p i) _ = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s • t) p i) _ = _
      rw [eq, eq, map_smul]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ N.sheets N.sheets x y z
      change g p _ ((t + u) p i) = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p _ ((s • u) p i) = _
      rw [eq, eq, map_smul]
      rfl
    · ext; exact eq ..

variable (M N P)

/-- Tensor product represents bilinear operations on sections. -/
def tensorUniversal : (M.tensor N).Hom P ≃ M.SecPairing N P :=
  _root_.Equiv.trans ⟨Hom.curry, Pairing.lift, Hom.lift_curry, Pairing.curry_lift⟩
    (_root_.Equiv.ofBijective _ Pairing.bijective_toSecPairing)

variable {M N P}

lemma tensorUniversal_app (f : (M.tensor N).Hom P) (U : X.Obj) (s : M.Sec U) (t : N.Sec U) :
    (tensorUniversal M N P f).app U s t = f.sec U ((M.tmul N).sec U s t) := rfl

variable {ι : Type*}

/-- Multilinear operations on sections. -/
@[ext]
structure SecMulti (M : ι → ModSh R) (N : ModSh R) where
  app (U : X.Obj) : MultilinearMap (R.Sec U) (fun i => (M i).Sec U) (N.Sec U)
  naturality {U V : X.Obj} (i : V ⟶ U) (s : ∀ j, (M j).Sec U) :
    app V (fun j => (s j).res i) = (app U s).res i

/-- Alternating operations on sections. -/
@[ext]
structure SecAlt (M : ModSh R) (N : ModSh R) (ι : Type*) where
  app (U : X.Obj) : M.Sec U [⋀^ι]→ₗ[R.Sec U] N.Sec U
  naturality {U V : X.Obj} (i : V ⟶ U) (s : ι → M.Sec U) :
    app V (fun j => (s j).res i) = (app U s).res i

variable [Finite ι]

def Alt.toSecAlt (f : Alt M N ι) : SecAlt M N ι :=
  ⟨f.sec, fun _ _ => rfl⟩

section

variable {M : ι → ModSh R}

def Multi.toSecMulti (f : Multi M N) : SecMulti M N :=
  ⟨f.sec, fun _ _ => rfl⟩

lemma exists_sec_pi {p : X.pt} (x : ∀ j, M j p) :
    ∃ (U : X.Obj) (i : X.ptOver U p) (s : ∀ j, (M j).Sec U), (fun j => s j p i) = x := by
  obtain ⟨U, i, s, rfl⟩ := (pi M).sheets.exists_sec x
  exact ⟨U, i, piSec M U s, rfl⟩

omit [Finite ι] in
private lemma eval_update [DecidableEq ι] {U : X.Obj} (p : X.pt) (i : X.ptOver U p)
    (s : ∀ j, (M j).Sec U) (j : ι) (t : (M j).Sec U) :
    Function.update (fun k => s k p i) j (t p i) =
      (fun k => Function.update s j t k p i) :=
  (funext (Function.apply_update (fun j (s : (M j).Sec U) => s p i) s j t)).symm

lemma Multi.bijective_toSecMulti :
    Function.Bijective (toSecMulti : Multi M N → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U, i, s, rfl⟩ := exists_sec_pi x
    exact congrArg (fun a => a.app U s p i) h
  · intro f
    let g (p : X.pt) : (∀ j, M j p) → N p := Sheets.secLift (a := (pi M).sheets)
      (fun U i s => f.app U (piSec M U s) p i)
      (fun U V a i s => congrArg (fun t : N.Sec V => t p i) (f.naturality a (piSec M U s)))
    have e (U : X.Obj) (s : (pi M).Sec U) p i :
        g p (s p i) = f.app U (piSec M U s) p i := Sheets.secLift_app _ _ i s
    have e' (U : X.Obj) (s : ∀ j, (M j).Sec U) p i :
        g p (fun j => s j p i) = f.app U s p i :=
      e U ((piSec M U).symm s) p i
    have hg : (pi M).sheets.Map N.sheets g :=
      fun U s hs =>
        let t := (pi M).sheets.mkSec s hs
        (f.app U (piSec M U t)).good.congr fun p i => (e U t p i).symm
    let g' (p : X.pt) : MultilinearMap (R p) (fun j => M j p) (N p) := {
      toFun := g p
      map_update_add' x j y z := by
        obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := (pi M).sheets.exists_sec₃
          (M j).sheets (M j).sheets x y z
        have he : s p i = fun k => piSec M U s k p i := rfl
        change g p (Function.update _ j ((t+v) p i)) = _
        rw [he, eval_update, eval_update, eval_update, e', e', e', MultilinearMap.map_update_add]
        rfl
      map_update_smul' x j y z := by
        obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := (pi M).sheets.exists_sec₃ R.sheets (M j).sheets x y z
        have he : s p i = fun k => piSec M U s k p i := rfl
        change g p (Function.update _ j ((t • v) p i)) = _
        rw [he, eval_update, eval_update, e', e', MultilinearMap.map_update_smul]
        rfl }
    exact ⟨⟨g', hg⟩, by ext; exact e' ..⟩

end

lemma Alt.bijective_toSecAlt :
    Function.Bijective (toSecAlt : Alt M N ι → _) := by
  classical
  constructor
  · intro f g h
    ext p x
    obtain ⟨U, i, s, rfl⟩ := exists_sec_pi (M := fun _ => M) x
    exact congrArg (fun a => a.app U s p i) h
  · intro f
    obtain ⟨g, hg⟩ := (Multi.bijective_toSecMulti (M := fun _ : ι => M) (N := N)).surjective
      ⟨fun U => (f.app U).toMultilinearMap, f.naturality⟩
    have e (U : X.Obj) (s : ι → M.Sec U) p i :
        g p (fun j => s j p i) = f.app U s p i :=
      congrArg (fun a => a.app U s p i) hg
    let g' (p : X.pt) : M p [⋀^ι]→ₗ[R p] N p := {
      toMultilinearMap := g p
      map_eq_zero_of_eq' x j k h ne := by
        obtain ⟨U, i, s, rfl⟩ := exists_sec_pi (M := fun _ => M) x
        let t := Function.update s j (s k)
        have ht : (fun a => t a p i) = (fun a => s a p i) := by
          funext a
          dsimp only [t]
          by_cases a = j
          · subst a; rw [Function.update_self]; exact h.symm
          · rw [Function.update_of_ne ‹_›]
        change g p _ = _
        rw [← ht, e, AlternatingMap.map_eq_zero_of_eq _ t (by simp [t, ne.symm]) ne]
        rfl }
    exact ⟨⟨g', g.good⟩, by ext; exact e ..⟩

variable (M N)

/-- Exterior power represents alternating operations on sections. -/
def exteriorUniversal (n : ℕ) : (M.exterior n).Hom N ≃ SecAlt M N (Fin n) :=
  _root_.Equiv.trans ⟨(M.wedgeSh n).postcomp, Alt.lift, Alt.lift_postcomp, Alt.postcomp_lift⟩
    (_root_.Equiv.ofBijective _ Alt.bijective_toSecAlt)

variable {M N}

lemma exteriorUniversal_app {n : ℕ} (f : (M.exterior n).Hom N)
    (U : X.Obj) (s : Fin n → M.Sec U) :
    (exteriorUniversal M N n f).app U s = f.sec U ((M.wedgeSh n).sec U s) := rfl

end ModSh

namespace RingSh.Realization

open Opposite MonoidalCategory

/-! ## Tensor comparison -/

section MathlibTensor

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (M N : PresheafOfModulesOfCommRing.{u} R)

def presheafTMul (U : Cᵒᵖ) :
    M.obj U →ₗ[R.obj U]
    N.obj U →ₗ[R.obj U] (M ⊗ N).obj U :=
  TensorProduct.mk _ _ _

lemma presheafTMul_naturality {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) (n : N.obj U) :
    (M ⊗ N).restrictₛₗ i (presheafTMul M N U m n) =
      presheafTMul M N V (M.restrictₛₗ i m) (N.restrictₛₗ i n) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul i m n

variable {M N} {M' N' P : PresheafOfModulesOfCommRing.{u} R}

lemma presheafTMul_ext {f g : M ⊗ N ⟶ P}
    (h : ∀ U m n, f.app U (presheafTMul M N U m n) = g.app U (presheafTMul M N U m n)) :
    f = g :=
  PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext (h U)

lemma presheafTMul_map (f : M ⟶ M') (g : N ⟶ N') (U : Cᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (f ⊗ₘ g).app U (presheafTMul M N U m n) =
      presheafTMul M' N' U (f.app U m) (g.app U n) :=
  ModuleCat.MonoidalCategory.tensorHom_tmul (f.app' U) (g.app' U) m n

lemma exists_tensor_app
    (φ : ∀ U, M.obj U →ₗ[R.obj U]
      N.obj U →ₗ[R.obj U] P.obj U)
    (h : ∀ ⦃U V⦄ (i : U ⟶ V) m n,
      φ V (M.restrictₛₗ i m) (N.restrictₛₗ i n) = P.restrictₛₗ i (φ U m n)) :
    ∃ f : M ⊗ N ⟶ P, ∀ U m n, f.app U (presheafTMul M N U m n) = φ U m n := by
  let g (U) : (M ⊗ N).obj U ⟶ P.obj U := ModuleCat.ofHom (TensorProduct.lift (φ U))
  have e U m n : g U (presheafTMul M N U m n) = φ U m n := TensorProduct.lift.tmul m n
  refine ⟨{ app := g, naturality := ?_ }, e⟩
  intro U V i
  refine ModuleCat.MonoidalCategory.tensor_ext (fun m n => ?_)
  change g V ((M ⊗ N).restrictₛₗ i (presheafTMul M N U m n)) =
    P.restrictₛₗ i (g U (presheafTMul M N U m n))
  rw [presheafTMul_naturality, e, e, h]

end MathlibTensor

variable {J : GrothendieckTopology X.Obj}
variable {R : RingSh.{u, v} X} {R' : Sheaf J CommRingCat.{max u v}}

abbrev asRingSheaf (R' : Sheaf J CommRingCat.{max u v}) : Sheaf J RingCat :=
  (sheafCompose _ (forget₂ _ RingCat)).obj R'

variable (e : Realization R (asRingSheaf R')) (M N : ModSh.{u, v, max u v} R)

abbrev presheafModFunctor :
    ModSh.{u, v, max u v} R ⥤ PresheafOfModules (R'.obj ⋙ forget₂ _ RingCat) :=
  e.modFunctor ⋙ SheafOfModules.forget _

abbrev presheafTensor := e.presheafModFunctor.obj M ⊗ e.presheafModFunctor.obj N

def secTMul (U : X.Obj) :
    M.Sec U → N.Sec U → (e.presheafTensor M N).obj (op U) :=
  fun s t => presheafTMul _ _ (op U) s t

variable {M N} {P : ModSh.{u, v, max u v} R}

def secPairing (f : e.presheafTensor M N ⟶ e.presheafModFunctor.obj P) :
    M.SecPairing N P where
  app U := by
    let g := LinearMap.compr₂
      (presheafTMul (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) (op U))
      (f.app (op U)).hom
    exact LinearMap.mk₂ _ (fun x y => g x y)
      (fun x y z => g.map_add₂ x y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact g.map_smul₂ r x y)
      (fun x y z => (g x).map_add y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact (g x).map_smul r y)
  naturality {U V} i s t := by
    have eq := PresheafOfModules.naturality_apply f i.op (e.secTMul M N U s t)
    exact (congrArg (f.app (op V))
      (presheafTMul_naturality (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) i.op s t).symm).trans eq

lemma bijective_secPairing :
    Function.Bijective (e.secPairing (M := M) (N := N) (P := P)) := by
  constructor
  · intro f g h
    exact presheafTMul_ext fun U m n => congrArg (fun a => a.app U.unop m n) h
  · intro g
    obtain ⟨f, h⟩ := exists_tensor_app
      (M := e.presheafModFunctor.obj M)
      (N := e.presheafModFunctor.obj N)
      (P := e.presheafModFunctor.obj P)
      (fun U => LinearMap.mk₂ _ (fun m n => g.app U.unop m n)
        (fun x y z => (g.app U.unop).map_add₂ x y z)
        (fun r x y => (g.app U.unop).map_smul₂ (e.app _ r) x y)
        (fun x y z => (g.app U.unop x).map_add y z)
        (fun r x y => (g.app U.unop x).map_smul (e.app _ r) y))
      (fun _ _ i m n => g.naturality i.unop m n)
    exact ⟨f, ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => h (op U) s t)⟩

variable (M N)

def tensorArrow : e.presheafTensor M N ⟶ e.presheafModFunctor.obj (M.tensor N) :=
  (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose

lemma tensorArrow_tmul (U : X.Obj) (s : M.Sec U) (t : N.Sec U) :
    (e.tensorArrow M N).app (op U) (e.secTMul M N U s t) =
      ((M.tmul N).sec U s t : (M.tensor N).Sec U) :=
  congrArg (fun a => a.app U s t)
    (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose_spec

lemma bijective_comp_tensorArrow :
    Function.Bijective (fun f : (M.tensor N).Hom P =>
      e.tensorArrow M N ≫ e.presheafModFunctor.map f) := by
  have h (f : (M.tensor N).Hom P) :
      e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f) =
      M.tensorUniversal N P f := by
    refine ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => ?_)
    exact congrArg (f.sec U) (e.tensorArrow_tmul M N U s t)
  rw [← Function.Bijective.of_comp_iff' e.bijective_secPairing]
  change Function.Bijective (fun f : (M.tensor N).Hom P =>
    e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f))
  simp_rw [h]
  exact (M.tensorUniversal N P).bijective

variable {M N} {M' N' : ModSh.{u, v, max u v} R}

lemma tensorArrow_naturality (f : M.Hom M') (g : N.Hom N') :
    (e.presheafModFunctor.map f ⊗ₘ e.presheafModFunctor.map g) ≫ e.tensorArrow M' N' =
      e.tensorArrow M N ≫ e.presheafModFunctor.map (f.tensor g) := by
  apply presheafTMul_ext
  rintro ⟨U⟩ s t
  let x : M.Sec U := s
  let y : N.Sec U := t
  have h := presheafTMul_map (e.presheafModFunctor.map f) (e.presheafModFunctor.map g) (op U) s t
  refine (congrArg ((e.tensorArrow M' N').app (op U)) h).trans
    ((e.tensorArrow_tmul M' N' U (f.sec U x) (g.sec U y)).trans ?_)
  refine Eq.trans ?_ (congrArg ((f.tensor g).sec U) (e.tensorArrow_tmul M N U x y)).symm
  exact Sheets.Hom.ext (funext fun p => funext fun i => (f.tensor_tmul g p (x p i) (y p i)).symm)

variable (M N)

private lemma isIso_adj_equivalence {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : E ⥤ D) [F.IsEquivalence] {L : C ⥤ D} {G : D ⥤ C} (a : L ⊣ G)
    {c : C} {m : E} (f : c ⟶ G.obj (F.obj m))
    (h : ∀ n, Function.Bijective (fun g : m ⟶ n => f ≫ G.map (F.map g))) :
    IsIso ((a.homEquiv _ _).symm f) := by
  let x := (a.homEquiv _ _).symm f
  have he (n : E) : Function.Bijective (fun g : F.obj m ⟶ F.obj n => x ≫ g) := by
    apply (Function.Bijective.of_comp_iff _ (show Function.Bijective
      (F.map : (m ⟶ n) → _) from ⟨F.map_injective, F.map_surjective⟩)).mp
    apply ((a.homEquiv c (F.obj n)).bijective.of_comp_iff' _).mp
    simpa only [Function.comp_def, x, a.homEquiv_naturality_right,
      _root_.Equiv.apply_symm_apply] using h n
  obtain ⟨n, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage F (L.obj c)
  obtain ⟨g, hg⟩ := (he n).surjective j.inv
  dsimp only at hg
  change IsIso x
  have hx : x ≫ g ≫ j.hom = 𝟙 _ := by rw [← Category.assoc, hg];simp
  exact ⟨g ≫ j.hom, hx, (he m).injective (by simp [← Category.assoc, hg])⟩

section

open scoped ToposInterop

def modSheafify (R' : Sheaf J CommRingCat.{max u v}) :
    PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
      SheafOfModules (asRingSheaf R') :=
  PresheafOfModules.sheafification (R₀ := (asRingSheaf R').obj) (𝟙 (asRingSheaf R').obj)

def sheafifyAdj (S : Sheaf J RingCat.{max u v}) :
    PresheafOfModules.sheafification.{max u v} (𝟙 S.obj) ⊣ SheafOfModules.forget S :=
  PresheafOfModules.sheafificationAdjunction.{max u v} (𝟙 S.obj)

def modSheafifyAdj (R' : Sheaf J CommRingCat.{max u v}) :
    modSheafify R' ⊣ (SheafOfModules.forget (asRingSheaf R') :
      _ ⥤ PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat)) :=
  sheafifyAdj _

end

variable {L : PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
    SheafOfModules (asRingSheaf R')}
  (a : L ⊣ SheafOfModules.forget (asRingSheaf R'))

def tensorCompare :
    L.obj (e.presheafTensor M N) ⟶
    e.modFunctor.obj (M.tensor N) :=
  (a.homEquiv _ _).symm (e.tensorArrow M N)

lemma tensorCompare_adj :
    a.homEquiv _ _ (e.tensorCompare M N a) =
      e.tensorArrow M N :=
  _root_.Equiv.apply_symm_apply _ _

instance : IsIso (e.tensorCompare M N a) :=
  isIso_adj_equivalence e.modFunctor a (m := M.tensor N) (e.tensorArrow M N)
    (fun _ => e.bijective_comp_tensorArrow M N)

/-- Comparison with the sheafification of the Mathlib presheaf tensor product.
Use e.g. `modSheafifyAdj` as adjunction, the one in Mathlib for identity change
of rings. `tensorCompare_adj` and `tensorArrow_tmul` say that pure tensors on the
presheaf side go to pure tensors on the concrete side.
-/
def tensorComparison :
    L.obj (e.presheafTensor M N) ≅
    e.modFunctor.obj (M.tensor N) :=
  asIso (e.tensorCompare M N a)

variable {M N}

private lemma adj_naturality {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) {c c' : C} {d d' : D}
    (x : c ⟶ G.obj d) (x' : c' ⟶ G.obj d') (u : c ⟶ c') (v : d ⟶ d')
    (h : u ≫ x' = x ≫ G.map v) :
    F.map u ≫ (a.homEquiv _ _).symm x' = (a.homEquiv _ _).symm x ≫ v := by
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right,
    _root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply, h]

lemma tensorCompare_naturality (f : M.Hom M') (g : N.Hom N') :
    L.map
      (e.presheafModFunctor.map f ⊗ₘ e.presheafModFunctor.map g) ≫
        e.tensorCompare M' N' a =
      e.tensorCompare M N a ≫ e.modFunctor.map (f.tensor g) :=
  adj_naturality a
    (c := e.presheafTensor M N) (c' := e.presheafTensor M' N')
    (d := e.modFunctor.obj (M.tensor N)) (d' := e.modFunctor.obj (M'.tensor N'))
    (e.tensorArrow M N) (e.tensorArrow M' N')
    (e.presheafModFunctor.map f ⊗ₘ e.presheafModFunctor.map g)
    (e.modFunctor.map (f.tensor g)) (e.tensorArrow_naturality f g)

end RingSh.Realization

end OAI.NumberTheory.Transcendence
