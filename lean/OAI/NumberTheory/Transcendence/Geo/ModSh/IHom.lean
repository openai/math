module

public import OAI.NumberTheory.Transcendence.Geo.QC.Finite
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor

/-!
# Internal hom with finitely presented source

On a ringed space, given `h : M.FP`, we construct the internal hom
`h.ihom N` with stalks the actual spaces of linear maps. The key inputs
from the QC API are existence and uniqueness of a regular germ inducing
each such map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R} {Q : ModSh R}
  {x : X} {U : Set X}

namespace FP

variable (h : M.FP)

def ihomGerms (N : ModSh R) : GermData R (fun x ↦ M x →ₗ[R x] N x) where
  RegAt := M.HomRegAt N
  congr := HomRegAt.congr
  eventually := HomRegAt.eventually
  exists_regAt := (h _).exists_homRegAt
  local_eq := (h.ft _).eventually_eq
  zero := M.homRegAt_zero N _
  add := HomRegAt.add
  neg := HomRegAt.neg
  smul ha hf := HomRegAt.smul hf ha

abbrev ihom (N : ModSh R) : ModSh R :=
  { (h.ihomGerms N).modSh with
    stalk := fun x ↦ M x →ₗ[R x] N x
    instAddCommGroup := fun x ↦ inferInstanceAs (AddCommGroup (M x →ₗ[R x] N x))
    instModule := fun x ↦ inferInstanceAs (Module (R x) (M x →ₗ[R x] N x)) }

lemma regAt_ihom {f : ∀ x, M x →ₗ[R x] N x} :
    (h.ihom N).RegAt x f ↔ M.HomRegAt N x f :=
  (h.ihomGerms N).regAt_modSh

lemma regAt_ihom_iff {f : ∀ x, M x →ₗ[R x] N x} :
    (h.ihom N).RegAt x f ↔ ∀ s, M.RegAt x s → N.RegAt x (fun y ↦ f y (s y)) :=
  h.regAt_ihom.trans ⟨fun hf _ ↦ hf.regAt, (h.ft x).homRegAt⟩

lemma regOn_ihom {f : ∀ x, M x →ₗ[R x] N x} :
    (h.ihom N).RegOn U f ↔ M.HomRegOn N U f :=
  ⟨fun hf _ hx s ↦ h.regAt_ihom_iff.mp (hf hx) s, fun hf _ hx ↦ h.regAt_ihom_iff.mpr (hf hx)⟩

def eval (N : ModSh R) : (h.ihom N).Pairing M N where
  stalk _ := LinearMap.id
  good := Sheets.map₂_of_regAt fun _ _ s hf ↦ h.regAt_ihom_iff.mp hf s

@[simp] lemma eval_stalk (N : ModSh R) (x : X) :
    h.eval N x = LinearMap.id := rfl

def curry (b : N.Pairing M P) : N.Hom (h.ihom P) where
  stalk := b
  good := Sheets.map_of_regAt fun _ _ ht ↦
    h.regAt_ihom_iff.mpr fun _ hs ↦ b.good.regAt ht hs

def uncurry (f : N.Hom (h.ihom P)) : N.Pairing M P :=
  (h.eval P).precomp f (.id _)

@[simp] lemma curry_stalk (b : N.Pairing M P) (x : X) : h.curry b x = b x := rfl
@[simp] lemma uncurry_stalk (f : N.Hom (h.ihom P)) (x : X) : h.uncurry f x = f x := rfl

@[simp] lemma uncurry_curry (b : N.Pairing M P) : h.uncurry (h.curry b) = b := by ext; rfl
@[simp] lemma curry_uncurry (f : N.Hom (h.ihom P)) : h.curry (h.uncurry f) = f := by ext; rfl

def ihomAdj (N : ModSh R) (P : ModSh R) :
    (N.tensor M).Hom P ≃ N.Hom (h.ihom P) where
  toFun f := h.curry f.curry
  invFun f := (h.uncurry f).lift
  left_inv _ := by simp
  right_inv _ := by simp
def ihomSections (N : ModSh R) : (h.ihom N).Sections ≃+ M.Hom N where
  toFun s := (h.eval N).applySections s
  invFun f := {
    app x _ := f x
    map := by
      have hg : (h.ihom N).sheets.Global f :=
        Sheets.global_of_regAt fun x ↦ h.regAt_ihom.mpr (f.homRegAt x)
      exact fun _ _ _ ↦ hg _ }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl

@[simp] lemma ihomSections_stalk (s : (h.ihom N).Sections) (x : X) :
    h.ihomSections N s x = s x () := rfl

@[simp] lemma ihomSections_symm_apply (f : M.Hom N) (x : X) (u : Unit) :
    (h.ihomSections N).symm f x u = f x := rfl

def postcomp (f : N.Hom P) : (h.ihom N).Hom (h.ihom P) where
  stalk x := (f x).compRight (R x)
  good := (h.curry ((h.eval N).postcomp f)).good

@[simp] lemma postcomp_stalk (f : N.Hom P) (x : X) :
    h.postcomp f x = (f x).compRight (R x) := rfl

variable (k : N.FP)

def precomp (P : ModSh R) (f : M.Hom N) : (k.ihom P).Hom (h.ihom P) where
  stalk x := (f x).lcomp (R x) (P x)
  good := (h.curry ((k.eval P).precomp (.id _) f)).good

@[simp] lemma precomp_stalk (f : M.Hom N) (x : X) :
    h.precomp k P f x = (f x).lcomp (R x) (P x) := rfl

def composition (P : ModSh R) : (k.ihom P).Pairing (h.ihom N) (h.ihom P) where
  stalk x := LinearMap.llcomp (R x) (M x) (N x) (P x)
  good := Sheets.map₂_of_regAt fun _ _ _ hg hf ↦ h.regAt_ihom.mpr
    ((k.regAt_ihom.mp hg).comp (h.regAt_ihom.mp hf))

@[simp] lemma composition_stalk (P : ModSh R) (x : X) :
    h.composition k P x = LinearMap.llcomp (R x) (M x) (N x) (P x) := rfl

def ihomCongr (e : M.Equiv N) (d : P.Equiv Q) :
    (h.ihom P).Equiv (k.ihom Q) where
  stalk x := (e x).arrowCongr (d x)
  good := ((k.postcomp d.toHom).comp (k.precomp h P e.symm.toHom)).good

@[simp] lemma ihomCongr_stalk (e : M.Equiv N) (d : P.Equiv Q) (x : X) :
    h.ihomCongr k e d x = (e x).arrowCongr (d x) := rfl

end FP

end OAI.NumberTheory.Transcendence.ModSh
