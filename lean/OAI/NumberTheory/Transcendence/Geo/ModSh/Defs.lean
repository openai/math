module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

structure RingSh (S : Site.{u}) where
  stalk : S.pt → Type v
  [instCommRing (p : S.pt) : CommRing (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_one {U : S.Obj} : sheets.Good (1 : S.Fam stalk U)
  good_mul {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s * t)

attribute [instance] RingSh.instCommRing

instance {S : Site.{u}} : CoeFun (RingSh.{u,v} S) (fun _ ↦ S.pt → Type v) :=
  ⟨RingSh.stalk⟩

structure ModSh {S : Site.{u}} (R : RingSh.{u,v} S) where
  stalk : S.pt → Type w
  [instAddCommGroup (p : S.pt) : AddCommGroup (stalk p)]
  [instModule (p : S.pt) : Module (R p) (stalk p)]
  sheets : Sheets stalk
  good_zero {U : S.Obj} : sheets.Good (0 : S.Fam stalk U)
  good_add {U : S.Obj} {s t : S.Fam stalk U} :
    sheets.Good s → sheets.Good t → sheets.Good (s + t)
  good_neg {U : S.Obj} {s : S.Fam stalk U} :
    sheets.Good s → sheets.Good (-s)
  good_smul {U : S.Obj} {a : S.Fam R U} {s : S.Fam stalk U} :
    R.sheets.Good a → sheets.Good s → sheets.Good (a • s)

attribute [instance] ModSh.instAddCommGroup ModSh.instModule

instance {S : Site.{u}} {R : RingSh.{u,v} S} :
    CoeFun (ModSh.{u,v,w} R) (fun _ ↦ S.pt → Type w) :=
  ⟨ModSh.stalk⟩

namespace RingSh

variable (R : RingSh S)

abbrev Fam := S.Fam R
abbrev Raw := ∀ p, R p
abbrev Good {U : S.Obj} := R.sheets.Good (U := U)

instance : R.sheets.Additive where
  zero _ := R.good_zero
  add _ _ _ := R.good_add
  neg _ _ := R.good_neg

/-- The regular module over a sheaf of rings. -/
abbrev self : ModSh R where
  stalk := R
  sheets := R.sheets
  good_zero := R.good_zero
  good_add := R.good_add
  good_neg := R.good_neg
  good_smul := R.good_mul

end RingSh

variable {R : RingSh S}

namespace ModSh

variable (M : ModSh R)

abbrev Fam := S.Fam M
abbrev Raw := ∀ p, M p
abbrev Good {U : S.Obj} := M.sheets.Good (U := U)

instance : M.sheets.Additive where
  zero _ := M.good_zero
  add _ _ _ := M.good_add
  neg _ _ := M.good_neg

abbrev toAbSh : AbSh S where
  stalk p := AddCommGrpCat.of (M p)
  sheets := M.sheets
  additive := by infer_instance

abbrev toSh : Sh S := ⟨_, M.sheets⟩

end ModSh

abbrev RingSh.toAbSh (R : RingSh S) := R.self.toAbSh
abbrev RingSh.toSh (R : RingSh S) := R.self.toSh

/-- Morphism of sheaves of rings on the same site. -/
@[ext] structure RingSh.Hom (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p →+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

/-- Morphism of modules over the same sheaf of rings. -/
@[ext] structure ModSh.Hom (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

namespace RingSh.Hom

variable {M : RingSh S} {N : RingSh S} {P : RingSh S} {Q : RingSh S}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →+* N p) := ⟨stalk⟩

def id (M : RingSh S) : M.Hom M where
  stalk _ := RingHom.id _
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = RingHom.id _ := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext; rfl

abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →+* N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_one' := funext fun _ ↦ map_one _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end RingSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}

instance : CoeFun (M.Hom N) (fun _ ↦ ∀ p, M p →ₗ[R p] N p) := ⟨stalk⟩

def id (M : ModSh R) : M.Hom M where
  stalk _ := LinearMap.id
  good _ _ h := h

@[simp] theorem id_stalk (p : S.pt) :
    id M p = LinearMap.id := rfl

def comp (g : N.Hom P) (f : M.Hom N) : M.Hom P where
  stalk p := (g p).comp (f p)
  good _ _ h := g.good (f.good h)

@[simp] theorem comp_stalk (g : N.Hom P) (f : M.Hom N) (p : S.pt) :
    g.comp f p = (g p).comp (f p) := rfl

@[simp] theorem id_comp (f : M.Hom N) : (id N).comp f = f := by ext; rfl

@[simp] theorem comp_id (f : M.Hom N) : f.comp (id M) = f := by ext; rfl

theorem comp_assoc (f : P.Hom Q) (g : N.Hom P) (h : M.Hom N) :
    (f.comp g).comp h = f.comp (g.comp h) := by ext; rfl

abbrev toAbSh (f : M.Hom N) : M.toAbSh.Hom N.toAbSh where
  app p := (f p).toAddMonoidHom
  map := f.good

abbrev toSheets (f : M.Hom N) : M.sheets.Hom N.sheets where
  app p := f p
  map := f.good

def rawMap (f : M.Hom N) : M.Raw →ₗ[R.Raw] N.Raw where
  toFun x p := f p (x p)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem rawMap_apply (f : M.Hom N) (x : M.Raw) (p : S.pt) :
    f.rawMap x p = f p (x p) := rfl

end ModSh.Hom

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

def subgroup (M : ModSh R) (N : ModSh R) :
    AddSubgroup (∀ p, M p →ₗ[R p] N p) where
  carrier := {f | M.sheets.Map N.sheets (fun p ↦ f p)}
  zero_mem' := fun _ _ _ ↦ N.good_zero
  add_mem' hf hg := fun _ _ h ↦ N.good_add (hf h) (hg h)
  neg_mem' hf := fun _ _ h ↦ N.good_neg (hf h)

instance : Zero (M.Hom N) := ⟨⟨0, fun _ _ _ ↦ N.good_zero⟩⟩

instance : Add (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk + g.stalk, (subgroup M N).add_mem f.good g.good⟩⟩

instance : Neg (M.Hom N) :=
  ⟨fun f ↦ ⟨-f.stalk, (subgroup M N).neg_mem f.good⟩⟩

instance : Sub (M.Hom N) :=
  ⟨fun f g ↦ ⟨f.stalk - g.stalk, (subgroup M N).sub_mem f.good g.good⟩⟩

instance : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩

instance : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩

instance : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem zero_stalk (p : S.pt) : (0 : M.Hom N) p = 0 := rfl
@[simp] theorem add_stalk (f g : M.Hom N) (p : S.pt) : (f+g) p = f p + g p := rfl
@[simp] theorem neg_stalk (f : M.Hom N) (p : S.pt) : (-f) p = -f p := rfl
@[simp] theorem sub_stalk (f g : M.Hom N) (p : S.pt) : (f-g) p = f p - g p := rfl

def stalkAddHom (p : S.pt) : M.Hom N →+ (M p →ₗ[R p] N p) where
  toFun f := f p
  map_zero' := rfl
  map_add' _ _ := rfl

end ModSh.Hom

@[ext] structure RingSh.Equiv (R : RingSh S) (T : RingSh S) where
  stalk (p : S.pt) : R p ≃+* T p
  good : R.sheets.Map T.sheets (fun p ↦ stalk p)

@[ext] structure ModSh.Equiv (M : ModSh R) (N : ModSh R) where
  stalk (p : S.pt) : M p ≃ₗ[R p] N p
  good : M.sheets.Map N.sheets (fun p ↦ stalk p)

@[ext] structure ModSh.Pairing (M : ModSh R) (N : ModSh R) (P : ModSh R) where
  stalk (p : S.pt) : M p →ₗ[R p] N p →ₗ[R p] P p
  good : M.sheets.Map₂ N.sheets P.sheets (fun p s t ↦ stalk p s t)

instance {T : RingSh S} : CoeFun (R.Equiv T) (fun _ ↦ ∀ p, R p ≃+* T p) :=
  ⟨RingSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} :
    CoeFun (M.Equiv N) (fun _ ↦ ∀ p, M p ≃ₗ[R p] N p) :=
  ⟨ModSh.Equiv.stalk⟩

instance {M : ModSh R} {N : ModSh R} {P : ModSh R} :
    CoeFun (M.Pairing N P) (fun _ ↦ ∀ p, M p →ₗ[R p] N p →ₗ[R p] P p) :=
  ⟨ModSh.Pairing.stalk⟩

end OAI.NumberTheory.Transcendence
