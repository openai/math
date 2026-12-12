module

public import Mathlib.Algebra.Category.Ring.Limits
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sections
public import OAI.NumberTheory.Transcendence.ToposInterop.AbelianSheaves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v w

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

/-! ## Lifting binary operations -/

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C} {p : S.pt}

lemma exists_sec₂ (a : Sheets A) (b : Sheets B) (x : A p) (y : B p) :
    ∃ (U : S.Obj) (i : S.ptOver U p) (s : a.Sec U) (t : b.Sec U),
      s p i = x ∧ t p i = y := by
  obtain ⟨U, i, s, rfl⟩ := a.exists_sec x
  obtain ⟨V, j, f, rfl, t, rfl⟩ := b.exists_sec_over i y
  exact ⟨V, j, s.res f, t, rfl, rfl⟩

lemma exists_sec₃ (a : Sheets A) (b : Sheets B) (c : Sheets C)
    (x : A p) (y : B p) (z : C p) :
    ∃ (U : S.Obj) (i : S.ptOver U p) (s : a.Sec U) (t : b.Sec U) (v : c.Sec U),
      s p i = x ∧ t p i = y ∧ v p i = z := by
  obtain ⟨U, i, s, t, rfl, rfl⟩ := a.exists_sec₂ b x y
  obtain ⟨V, j, f, rfl, v, rfl⟩ := c.exists_sec_over i z
  exact ⟨V, j, s.res f, t.res f, v, rfl, rfl, rfl⟩

lemma exists_op (m : ∀ U, a.Sec U → b.Sec U → c.Sec U)
    (h : ∀ ⦃U V⦄ (f : V ⟶ U) s t, m V (s.res f) (t.res f) = (m U s t).res f) :
    ∃ op : ∀ p, A p → B p → C p, a.Map₂ b c op ∧
      ∀ (U : S.Obj) (s : a.Sec U) (t : b.Sec U) p x,
        op p (s p x) (t p x) = m U s t p x := by
  let F := (Sh.mk _ a).presheaf
  let G := (Sh.mk _ b).presheaf
  let op (p : S.pt) : A p → B p → C p := fun x y =>
    S.germLift₂ F G (fun U i s t => m U s t p i)
      (fun U V f i s t => congrArg (fun z : c.Sec V => z p i) (h f s t))
      (secLift (a := a) (fun _ => S.germ F) (fun _ _ => S.germ_map F) x)
      (secLift (a := b) (fun _ => S.germ G) (fun _ _ => S.germ_map G) y)
  have eq (U : S.Obj) (s : a.Sec U) (t : b.Sec U) p x :
      op p (s p x) (t p x) = m U s t p x := by
    dsimp only [op]
    erw [secLift_app, secLift_app, Site.germLift₂_germ]
  exact ⟨op, fun U s t hs ht =>
    (m U (a.mkSec s hs) (b.mkSec t ht)).good.congr
      (fun p x => (eq U _ _ p x).symm), eq⟩

end Sheets

/-- Module structures on sections lift to module structures on stalks. -/
lemma AbSh.exists_module (A : AbSh S) (R : RingSh S) [∀ U, Module (R.Sec U) (A.Sec U)]
    (h : ∀ ⦃U V : S.Obj⦄ (f : V ⟶ U) (r : R.Sec U) (s : A.Sec U),
      (r • s).res f = r.res f • s.res f) :
    ∃ _ : ∀ p, Module (R p) (A.stalk p),
      R.sheets.HasSMul A.sheets ∧
      ∀ (U : S.Obj) (r : R.Sec U) (s : A.Sec U) p x, r p x • s p x = (r • s) p x := by
  obtain ⟨m, hm, eq⟩ := Sheets.exists_op
    (fun U (r : R.Sec U) (s : A.Sec U) => r • s) (fun _ _ f r s => (h f r s).symm)
  let inst (p) : SMul (R p) (A.stalk p) := ⟨m p⟩
  change ∀ U (r : R.Sec U) (s : A.Sec U) p x, r p x • s p x = (r • s) p x at eq
  have ra U (r r' : R.Sec U) p x : r p x + r' p x = (r + r') p x := rfl
  have sa U (s s' : A.Sec U) p x : s p x + s' p x = (s + s') p x := rfl
  refine ⟨fun p => {
    one_smul x := by
      obtain ⟨U, i, s, rfl⟩ := A.sheets.exists_sec x
      change (1 : R.Sec U) p i • s p i = _
      rw [eq, one_smul]
    mul_smul x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ R.sheets A.sheets x y z
      change (s*t) p i • v p i = _
      rw [eq, eq, eq, mul_smul]
    smul_zero x := by
      obtain ⟨U, i, s, rfl⟩ := R.sheets.exists_sec x
      change s p i • (0 : A.Sec U) p i = _
      rw [eq, smul_zero]; rfl
    zero_smul x := by
      obtain ⟨U, i, s, rfl⟩ := A.sheets.exists_sec x
      change (0 : R.Sec U) p i • s p i = _
      rw [eq, zero_smul]; rfl
    smul_add x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ A.sheets A.sheets x y z
      rw [sa, eq, eq, eq, sa, smul_add]
    add_smul x y z := by
      obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ R.sheets A.sheets x y z
      rw [ra, eq, eq, eq, sa, add_smul] }, ⟨hm⟩, eq⟩

namespace RingSh

/-- A comparison identifies a concrete ring sheaf with a Mathlib ring sheaf on the
same site. Allows for propositionally equal topologies (such as for the usual site
on a space). -/
structure Realization (R : RingSh S) (R' : Sheaf J RingCat) where
  topology_eq : S.topology = J
  app (U : S.Obj) : R'.obj.obj (op U) ≃+* R.Sec U
  naturality {U V : S.Obj} (f : V ⟶ U) (r : R'.obj.obj (op U)) :
    app V (R'.obj.map f.op r) = (app U r).res f

namespace Realization

section Helpers

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat}
  {M N : SheafOfModules.{u} R}

def homMk (f : ∀ U, M.val.obj (op U) →+ N.val.obj (op U))
    (nat : ∀ ⦃U V : C⦄ (i : V ⟶ U) x,
      f V (M.val.restrictₛₗ i.op x) = N.val.restrictₛₗ i.op (f U x))
    (smul : ∀ U (r : R.obj.obj (op U)) x, f U (r • x) = r • f U x) : M ⟶ N :=
  ⟨PresheafOfModules.homMk {
    app U := AddCommGrpCat.ofHom (f U.unop)
    naturality _ _ i := ConcreteCategory.hom_ext _ _ (nat i.unop)
  } (fun U => smul U.unop)⟩

lemma isIso_iff_bijective (f : M ⟶ N) :
    IsIso f ↔ ∀ U, Function.Bijective (f.val.app (op U)) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.forget R),
      ← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf R.obj),
      NatTrans.isIso_iff_isIso_app]
  simp only [ConcreteCategory.isIso_iff_bijective]
  exact ⟨fun h U => h (op U), fun h U => h U.unop⟩

def isoMk (f : ∀ U, M.val.obj (op U) ≃+ N.val.obj (op U))
    (nat : ∀ ⦃U V : C⦄ (i : V ⟶ U) x,
      f V (M.val.restrictₛₗ i.op x) = N.val.restrictₛₗ i.op (f U x))
    (smul : ∀ U (r : R.obj.obj (op U)) x, f U (r • x) = r • f U x) : M ≅ N :=
  let g : M ⟶ N := homMk (fun U => (f U).toAddMonoidHom) nat smul
  have : IsIso g := (isIso_iff_bijective g).mpr (fun U => (f U).bijective)
  asIso g

end Helpers

variable {R : RingSh S} {R' : Sheaf J RingCat}
variable (e : Realization R R')

lemma naturality_symm {U V : S.Obj} (f : V ⟶ U) (r : R.Sec U) :
    (e.app V).symm (r.res f) = R'.obj.map f.op ((e.app U).symm r) := by
  apply (e.app V).injective
  rw [RingEquiv.apply_symm_apply, naturality, RingEquiv.apply_symm_apply]

open scoped ToposInterop

scoped instance (R : RingSh S) : Category (ModSh R) where
  Hom := ModSh.Hom
  id := ModSh.Hom.id
  comp f g := g.comp f
  id_comp := ModSh.Hom.comp_id
  comp_id := ModSh.Hom.id_comp
  assoc _ _ _ := (ModSh.Hom.comp_assoc ..).symm

scoped instance (R : RingSh S) : Preadditive (ModSh R) where
  homGroup M N := inferInstanceAs (AddCommGroup (M.Hom N))
  add_comp _ _ _ _ _ h := ModSh.Hom.ext (funext fun p => LinearMap.ext fun _ =>
    map_add (ModSh.Hom.stalk h p) _ _)
  comp_add _ _ _ _ _ _ := rfl

@[implicit_reducible]
def modObj (M : ModSh.{_, _, w} R) : SheafOfModules.{max u w} R' :=
  let inst (U : S.Objᵒᵖ) : Module (R'.obj.obj U) (M.toAbSh.presheaf.obj U) :=
    Module.compHom (M.Sec U.unop) (e.app U.unop).toRingHom
  ⟨PresheafOfModules.ofPresheaf M.toAbSh.presheaf (by
    intro U V i r m
    change M.Sec U.unop at m
    change (e.app U.unop r • m).res i.unop = e.app V.unop (R'.obj.map i.unop.op r) • m.res i.unop
    rw [e.naturality i.unop]
    rfl), (M.toAbSh.toSheaf e.topology_eq).property⟩

@[implicit_reducible]
def modFunctor : ModSh.{_, _, w} R ⥤ SheafOfModules.{max u w} R' where
  obj := e.modObj
  map f := homMk
    (fun U => (ModSh.Hom.sec f U).toAddMonoidHom)
    (fun _ _ _ _ => rfl)
    (fun U r x => (ModSh.Hom.sec f U).map_smul (e.app U r) x)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : e.modFunctor.Additive where
  map_add := rfl

instance : e.modFunctor.Faithful where
  map_injective {M N f g} h := by
    refine ModSh.Hom.ext <| funext fun p => LinearMap.ext fun x => ?_
    obtain ⟨U, i, s, rfl⟩ := M.sheets.exists_sec x
    exact congrArg (fun a : e.modObj M ⟶ e.modObj N =>
      (show N.Sec U from a.val.app (op U) s) p i) h

instance : e.modFunctor.Full where
  map_surjective {M N} g := by
    obtain ⟨f, hf⟩ := AbSh.Hom.bijective_onPresheaf
      (A := M.toAbSh) (B := N.toAbSh) |>.surjective
      ((PresheafOfModules.toPresheaf _).map g.val)
    have hg (U : S.Obj) (s : M.Sec U) p i :
        (show N.Sec U from g.val.app (op U) s) p i = f.app p (s p i) :=
      congrArg (fun a : M.toAbSh.presheaf ⟶ N.toAbSh.presheaf =>
        (a.app (op U) s).app p i) hf.symm
    have smul (p : S.pt) (r : R p) (x : M p) :
        (f.app p (r • x) : N p) = r • (f.app p x : N p) := by
      obtain ⟨U, i, t, s, rfl, rfl⟩ := R.sheets.exists_sec₂ M.sheets r x
      obtain ⟨r, rfl⟩ := (e.app U).surjective t
      change (f.app p ((e.app U r • s) p i) : N p) = _
      rw [← hg, ← hg]
      exact congrArg (fun s : N.Sec U => s p i) ((g.val.app (op U)).hom.map_smul r s)
    let f' : M.Hom N := ⟨fun p => { f.app p with map_smul' := smul p }, f.map⟩
    exact ⟨f', SheafOfModules.hom_ext ((PresheafOfModules.toPresheaf _).map_injective hf)⟩

private lemma mem_modEssImage (M : SheafOfModules.{max u w} R') (A : AbSh.{u, w} S)
    (d : ∀ U, A.Sec U ≃+ M.val.obj (op U))
    (hd : ∀ ⦃U V : S.Obj⦄ (i : V ⟶ U) x, d V (x.res i) = M.val.restrictₛₗ i.op (d U x)) :
    (e.modFunctor : ModSh.{_, _, w} R ⥤ _).essImage M := by
  let inst (U : S.Obj) : Module (R.Sec U) (A.Sec U) :=
    letI := Module.compHom (M.val.obj (op U)) (e.app U).symm.toRingHom
    (d U).module _
  have act (U : S.Obj) (r : R.Sec U) (x : A.Sec U) :
      d U (r • x) = (e.app U).symm r • d U x := (d U).apply_symm_apply _
  obtain ⟨mod, smul, eq⟩ := A.exists_module R (by
    intro U V i r x
    apply (d V).injective
    rw [hd, act, LinearMap.map_smulₛₗ, act, hd, e.naturality_symm]
    )
  let N : ModSh R := {
    stalk p := A.stalk p
    sheets := A.sheets
    good_zero := A.sheets.good_zero _
    good_add := Sheets.Good.add
    good_neg := Sheets.Good.neg
    good_smul := Sheets.Good.smul }
  refine ⟨N, ⟨isoMk d hd ?_⟩⟩
  intro U r x
  change A.Sec U at x
  exact (congrArg (d U) (Sheets.Hom.ext
    (funext fun p => funext fun i => eq U (e.app U r) x p i))).trans
    ((act U _ x).trans (by rw [RingEquiv.symm_apply_apply]; rfl))

instance : (e.modFunctor : ModSh.{_, _, max u w} R ⥤ _).EssSurj where
  mem_essImage M := by
    obtain ⟨A, ⟨d⟩⟩ := Functor.EssSurj.mem_essImage (Site.abFunctor.{u, max u w} S e.topology_eq)
      ((SheafOfModules.toSheaf _).obj M)
    let d' := (sheafToPresheaf _ _).mapIso d
    exact e.mem_modEssImage M A
      (fun U => (d'.app (op U)).addCommGroupIsoToAddEquiv)
      (fun _ _ i x => CategoryTheory.congr_fun (d'.hom.naturality i.op) x)

instance : (e.modFunctor : ModSh.{_, _, max u w} R ⥤ _).IsEquivalence := { }

@[implicit_reducible]
def modEquivalence : ModSh.{_, _, max u w} R ≌ SheafOfModules.{max u w} R' :=
  e.modFunctor.asEquivalence

variable {R : RingSh.{u, v} S} {R' : Sheaf J RingCat.{max u v}}
variable (e : Realization R R')

def unitIso : e.modFunctor.obj R.self ≅ SheafOfModules.unit R' :=
  (isoMk (fun U => (e.app U).toAddEquiv)
    (fun _ _ i x => e.naturality i x) (fun U r x => map_mul (e.app U) r x)).symm

end Realization

/-! ## Ring sheaves -/

open Limits

private lemma colimit_type_ring {C : Type u} [Category.{0} C] [IsFiltered C]
    (F : C ⥤ CommRingCat.{max u v}) :
    ∃ _ : CommRing (F ⋙ forget _).ColimitType,
      ∀ i, ∃ g : F.obj i →+* (F ⋙ forget _).ColimitType,
        ∀ x, g x = (F ⋙ forget _).ιColimitType i x := by
  have := preservesFilteredColimitsOfSize_shrink.{u, v, 0, max u v}
    (forget CommRingCat.{max u v})
  have : HasColimitsOfShape C CommRingCat.{max u v} :=
    hasColimitsOfShape_of_equivalence (equivSmallModel.{max u v} C).symm
  have hc := (Types.isColimit_iff_coconeTypesIsColimit _).mp
    ⟨isColimitOfPreserves (forget _) (colimit.isColimit F)⟩
  let e : (F ⋙ forget _).ColimitType ≃ (colimit F : CommRingCat) := hc.equiv
  let := e.commRing
  refine ⟨this, fun i => ⟨e.ringEquiv.symm.toRingHom.comp (colimit.ι F i).hom, fun x => ?_⟩⟩
  apply e.injective
  exact e.apply_symm_apply _

namespace Realization

scoped instance (S : Site.{u}) : Category (RingSh.{u, v} S) where
  Hom := RingSh.Hom
  id := RingSh.Hom.id
  comp f g := g.comp f
  id_comp := RingSh.Hom.comp_id
  comp_id := RingSh.Hom.id_comp
  assoc _ _ _ := (RingSh.Hom.comp_assoc ..).symm

end Realization

open scoped Realization

@[implicit_reducible]
def presheaf (R : RingSh.{u, v} S) : S.Objᵒᵖ ⥤ CommRingCat.{max u v} where
  obj U := CommRingCat.of (R.Sec U.unop)
  map i := CommRingCat.ofHom (R.res i.unop)
  map_id _ := by ext s p x; exact congrArg (s p) (S.map_id ..)
  map_comp _ _ := by ext s p x; exact congrArg (s p) (S.map_comp ..)

lemma isSheaf (R : RingSh S) : Presheaf.IsSheaf S.topology R.presheaf := by
  apply (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _)).mpr
  change Presheaf.IsSheaf _ R.toSh.presheaf
  exact R.toSh.isSheaf

@[implicit_reducible]
def toSheaf (R : RingSh.{u, v} S) (h : S.topology = J) : Sheaf J CommRingCat.{max u v} :=
  ⟨R.presheaf, h ▸ R.isSheaf⟩

@[implicit_reducible]
def ringFunctor (h : S.topology = J) : RingSh.{u, v} S ⥤ Sheaf J CommRingCat.{max u v} where
  obj R := R.toSheaf h
  map f := ⟨{
    app U := CommRingCat.ofHom (Hom.sec f U.unop)
    naturality _ _ _ := rfl
  }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (h : S.topology = J) : (ringFunctor h).Faithful where
  map_injective {M N f g} hfg := by
    refine Hom.ext (funext fun p => RingHom.ext fun x => ?_)
    obtain ⟨U, i, s, rfl⟩ := M.sheets.exists_sec x
    exact congrArg (fun a : M.toSheaf h ⟶ N.toSheaf h =>
      (show N.Sec U from a.hom.app (op U) s) p i) hfg

instance (h : S.topology = J) : (ringFunctor h).Full where
  map_surjective {M N} g := by
    obtain ⟨f, hf⟩ := AbSh.Hom.bijective_onPresheaf
      (A := M.toAbSh) (B := N.toAbSh) |>.surjective
      (Functor.whiskerRight g.hom (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat))
    let g' (U : S.Obj) : M.Sec U →+* N.Sec U := (g.hom.app (op U)).hom
    have hg (U : S.Obj) (s : M.Sec U) p i :
        g' U s p i = f.app p (s p i) :=
      congrArg (fun a : M.toAbSh.presheaf ⟶ N.toAbSh.presheaf =>
        (a.app (op U) s).app p i) hf.symm
    let f' : M.Hom N := ⟨fun p => {
      f.app p with
      map_one' := by
        obtain ⟨U, ⟨i⟩⟩ := S.inhabited p
        exact (hg U 1 p i).symm.trans (congrArg (fun t : N.Sec U => t p i) (map_one _))
      map_mul' x y := by
        obtain ⟨U, i, s, t, rfl, rfl⟩ := M.sheets.exists_sec₂ M.sheets x y
        change (f.app p ((s*t) p i) : N p) = (f.app p (s p i) : N p) * (f.app p (t p i) : N p)
        rw [← hg, ← hg, ← hg, map_mul]
        rfl }, f.map⟩
    refine ⟨f', ?_⟩
    ext U s
    exact Sheets.Hom.ext (funext fun p => funext fun i => (hg U.unop s p i).symm)

private lemma ring_ess_aux (h : S.topology = J) (R : Sheaf J CommRingCat.{max u v})
    (A : Sh.{u, v} S) (d : ∀ U, R.obj.obj (op U) ≃ A.sheets.Sec U)
    (hd : ∀ ⦃U V : S.Obj⦄ (i : V ⟶ U) x, d V (R.obj.map i.op x) = (d U x).res i)
    [∀ p, CommRing (A p)]
    (hg : ∀ U p (i : S.ptOver U p), ∃ g : R.obj.obj (op U) →+* A p,
      ∀ x, d U x p i = g x) :
    (ringFunctor.{u, v} h).essImage R := by
  choose g hg using hg
  have e0 U : (d U 0).app = 0 :=
    funext fun p => funext fun i => (hg U p i 0).trans (map_zero _)
  have e1 U : (d U 1).app = 1 :=
    funext fun p => funext fun i => (hg U p i 1).trans (map_one _)
  have ea U x y : (d U (x + y)).app = (d U x).app + (d U y).app := by
    funext p i; simp [hg]
  have em U x y : (d U (x * y)).app = (d U x).app * (d U y).app := by
    funext p i; simp [hg]
  have en U x : (d U (-x)).app = -(d U x).app := by
    funext p i; simp [hg]
  have surj U s (hs : A.sheets.Good s) : ∃ x, (d U x).app = s := by
    obtain ⟨x, hx⟩ := (d U).surjective (A.sheets.mkSec s hs)
    exact ⟨x, congrArg _ hx⟩
  let B : RingSh S := {
    stalk := A
    sheets := A.sheets
    good_zero {U} := by rw [← e0 U]; exact (d U _).good
    good_one {U} := by rw [← e1 U]; exact (d U _).good
    good_add {U s t} hs ht := by
      obtain ⟨_, rfl⟩ := surj U s hs; obtain ⟨_, rfl⟩ := surj U t ht
      rw [← ea]; exact (d U _).good
    good_mul {U s t} hs ht := by
      obtain ⟨_, rfl⟩ := surj U s hs; obtain ⟨_, rfl⟩ := surj U t ht
      rw [← em]; exact (d U _).good
    good_neg {U s} hs := by
      obtain ⟨_, rfl⟩ := surj U s hs
      rw [← en]; exact (d U _).good }
  let eqv U : R.obj.obj (op U) ≃+* B.presheaf.obj (op U) := {
    toEquiv := d U
    map_add' x y := Sheets.Hom.ext (ea U x y)
    map_mul' x y := Sheets.Hom.ext (em U x y) }
  let i : R.obj ≅ B.presheaf := NatIso.ofComponents
    (fun U => (eqv U.unop).toCommRingCatIso)
    (fun i => ConcreteCategory.hom_ext _ _ (hd i.unop))
  exact ⟨B, ⟨ObjectProperty.isoMk _ i.symm⟩⟩

instance (h : S.topology = J) : (ringFunctor.{u, max u v} h).EssSurj where
  mem_essImage R := by
    let X := (sheafCompose J (forget _)).obj R
    let A := S.assocSh X.obj
    let d := (sheafToPresheaf _ _).mapIso (S.eqvAssocSh h X)
    let d' U : R.obj.obj (op U) ≃ A.sheets.Sec U := (d.app (op U)).toEquiv
    have aux (p : S.pt) : ∃ _ : CommRing (A p),
        ∀ U (i : S.ptOver U p), ∃ g : R.obj.obj (op U) →+* A p,
          ∀ x, d' U x p i = g x := by
      obtain ⟨inst, h⟩ := colimit_type_ring
        ((Functor.Elements.π (S.fiber p)).op ⋙ R.obj)
      refine ⟨inst, fun U i => ?_⟩
      obtain ⟨g, hg⟩ := h (op ((S.fiber p).elementsMk U i))
      exact ⟨g, fun x => (hg x).symm⟩
    choose inst hg using aux
    exact ring_ess_aux h R A d'
      (fun _ _ i x => CategoryTheory.congr_fun (d.hom.naturality i.op) x)
      (fun U p => hg p U)

instance (h : S.topology = J) : (ringFunctor.{u, max u v} h).IsEquivalence := { }

@[implicit_reducible]
def ringEquivalence (h : S.topology = J) :
    RingSh.{u, max u v} S ≌ Sheaf J CommRingCat.{max u v} :=
  (ringFunctor h).asEquivalence

@[implicit_reducible]
def toRingSheaf (R : RingSh.{u, v} S) (h : S.topology = J) : Sheaf J RingCat.{max u v} :=
  (sheafCompose J (forget₂ CommRingCat RingCat)).obj (R.toSheaf h)

/-- The canonical comparison with the sheaf of sections. -/
def realization (R : RingSh S) (h : S.topology = J) : Realization R (R.toRingSheaf h) where
  topology_eq := h
  app U := RingEquiv.refl (R.Sec U)
  naturality _ _ := rfl

variable {R : RingSh.{u, v} S} {R' : Sheaf J RingCat.{max u v}}

/-- A comparison gives an isomorphism with the sheaf of sections. -/
def Realization.ringIso (e : Realization R R') : R' ≅ R.toRingSheaf e.topology_eq :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U => (e.app U.unop).toRingCatIso)
    (fun i => ConcreteCategory.hom_ext _ _ (e.naturality i.unop)))

end RingSh

/-! ## Isomorphisms -/

open scoped RingSh.Realization

namespace ModSh

variable {R : RingSh S} {M N : ModSh.{_, _, v} R}

abbrev Hom.asArrow (f : M.Hom N) : M ⟶ N := f

def Equiv.toIso (e : M.Equiv N) : M ≅ N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := Hom.ext (funext fun p => LinearMap.ext ((e p).symm_apply_apply))
  inv_hom_id := Hom.ext (funext fun p => LinearMap.ext ((e p).apply_symm_apply))

lemma isIso_iff_bijective (f : M.Hom N) :
    IsIso f.asArrow ↔ ∀ p, Function.Bijective (f p) := by
  constructor
  · intro _ p
    let g := Hom.stalk (inv f.asArrow) p
    have left : Function.LeftInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.hom_inv_id f.asArrow)
    have right : Function.RightInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.inv_hom_id f.asArrow)
    exact ⟨left.injective, right.surjective⟩
  · intro h
    exact (Equiv.ofBijective f h).toIso.isIso_hom

end ModSh

namespace RingSh

variable {M N : RingSh.{u, v} S}

abbrev Hom.asArrow (f : M.Hom N) : M ⟶ N := f

def Equiv.toIso (e : M.Equiv N) : M ≅ N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := Hom.ext (funext fun p => RingHom.ext ((e p).symm_apply_apply))
  inv_hom_id := Hom.ext (funext fun p => RingHom.ext ((e p).apply_symm_apply))

lemma isIso_iff_bijective (f : M.Hom N) :
    IsIso f.asArrow ↔ ∀ p, Function.Bijective (f p) := by
  constructor
  · intro _ p
    let g := Hom.stalk (inv f.asArrow) p
    have left : Function.LeftInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.hom_inv_id f.asArrow)
    have right : Function.RightInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.inv_hom_id f.asArrow)
    exact ⟨left.injective, right.surjective⟩
  · intro h
    exact (Equiv.ofBijective f h).toIso.isIso_hom

end RingSh

namespace RingSh.Realization

variable {R : RingSh S} {R' : Sheaf J RingCat} (e : Realization R R')
variable {M N : ModSh.{_, _, w} R}

/-- The sections are unchanged; scalar action transported. -/
def modSec (M : ModSh.{_, _, w} R) (U : S.Obj) :
    (e.modFunctor.obj M).val.obj (op U) ≃+ M.Sec U :=
  AddEquiv.refl _

lemma modSec_smul (U : S.Obj) (r : R'.obj.obj (op U)) x :
    e.modSec M U (r • x) = e.app U r • e.modSec M U x := rfl

lemma modSec_naturality {U V : S.Obj} (i : V ⟶ U) x :
    e.modSec M V ((e.modFunctor.obj M).val.restrictₛₗ i.op x) =
    M.res i (e.modSec M U x) := rfl

lemma modSec_map (f : M.Hom N) (U : S.Obj) x :
    e.modSec N U ((e.modFunctor.map f).val.app (op U) x) =
    f.sec U (e.modSec M U x) := rfl

end RingSh.Realization

end OAI.NumberTheory.Transcendence
