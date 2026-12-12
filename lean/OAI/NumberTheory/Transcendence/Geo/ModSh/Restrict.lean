module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map
public import Mathlib.Algebra.Module.RingHom

/-!
# Restriction of scalars for modules on a site

`σ.restrictMod M` is the restriction of scalars of `M` along
a ring map `σ`. We deliberately use ordinary (`semireducible`)
transparency: different module structures might be placed on the
same underlying sheaf. There is an explicit (identity on stalks)
semilinear map `σ.restrictMap M` to the original module.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {Y : Site} {f : Geom X Y}
  {R R' : RingSh X} {S S' : RingSh Y}

namespace RingSh.Hom

variable (σ : R'.Hom R) (M : ModSh R)

/-- Restriction of scalars. -/
def restrictMod : ModSh R' where
  stalk := M
  instModule p := Module.compHom (M p) (σ p)
  sheets := M.sheets
  good_zero := M.good_zero
  good_add := M.good_add
  good_neg := M.good_neg
  good_smul h h' := M.good_smul (σ.good h) h'

def restrictStalk (p : X.pt) : σ.restrictMod M p ≃+ M p :=
  AddEquiv.refl _

lemma restrictStalk_smul (p : X.pt) (r : R' p) (x : σ.restrictMod M p) :
    σ.restrictStalk M p (r • x) = σ p r • σ.restrictStalk M p x := rfl

lemma restrictStalk_symm_smul (p : X.pt) (r : R' p) (x : M p) :
    (σ.restrictStalk M p).symm (σ p r • x) = r • (σ.restrictStalk M p).symm x := rfl

def restrictMap : ModSh.Map (Map.ofId σ) (σ.restrictMod M) M where
  stalk p := {
    __ := σ.restrictStalk M p
    map_smul' := σ.restrictStalk_smul M p }
  good := by rw [Geom.pull_id]; exact Sheets.Map.id M.sheets

lemma restrictMap_stalk (p : X.pt) (x : σ.restrictMod M p) :
    σ.restrictMap M p x = σ.restrictStalk M p x := rfl

def restrictOver {A : X.pt → Type*} (a : Sheets A) :
    (σ.restrictMod M).Over a ≃+ M.Over a :=
  AddEquiv.refl _

lemma restrictOver_apply {A : X.pt → Type*} (a : Sheets A)
    (s : (σ.restrictMod M).Over a) (p : X.pt) (x : A p) :
    σ.restrictOver M a s p x = σ.restrictStalk M p (s p x) := rfl

lemma restrictOver_smul {A : X.pt → Type*} (a : Sheets A)
    (r : R'.Over a) (s : (σ.restrictMod M).Over a) :
    σ.restrictOver M a (r • s) = σ.over a r • σ.restrictOver M a s := rfl

variable {M} {M' : ModSh R}

def restrictModHom (u : M.Hom M') :
    (σ.restrictMod M).Hom (σ.restrictMod M') where
  stalk p := {
    toFun := u p
    map_add' := map_add (u p)
    map_smul' := fun r x ↦ map_smul (u p) (σ p r) (σ.restrictStalk M p x) }
  good := u.good

@[simp] lemma restrictStalk_restrictModHom (u : M.Hom M') (p : X.pt)
    (x : σ.restrictMod M p) :
    σ.restrictStalk M' p (σ.restrictModHom u p x) = u p (σ.restrictStalk M p x) := rfl

end RingSh.Hom

namespace ModSh.Map

variable {φ : RingSh.Map f S R} {M : ModSh R} {N : ModSh S}

abbrev toSheets (u : Map φ N M) : (f.pullSheets N.sheets).Hom M.sheets :=
  ⟨_, u.good⟩

/-- A module map is a map from the pulled back module (as a plain sheaf)
to the target with scalars restricted along the ring map. -/
def restrictEquiv (φ : RingSh.Map f S R) (N : ModSh S) (M : ModSh R) :
    Map φ N M ≃ (f.pullMod N).Hom (φ.toHom.restrictMod M) where
  toFun u := {
    stalk p := {
      toFun := u p
      map_add' := map_add (u p)
      map_smul' := (u p).map_smulₛₗ }
    good := u.good }
  invFun u := {
    stalk p := {
      toFun := u p
      map_add' := map_add (u p)
      map_smul' := map_smul (u p) }
    good := u.good }
  left_inv _ := rfl
  right_inv _ := rfl

lemma restrictEquiv_apply (u : Map φ N M) (p : X.pt) (x : N (f p)) :
    φ.toHom.restrictStalk M p (restrictEquiv φ N M u p x) = u p x := rfl

def restrictBoth (u : Map φ N M)
    (τ : S'.Hom S) (σ : R'.Hom R) (ψ : RingSh.Map f S' R')
    (h : ∀ p r, φ p (τ (f p) r) = σ p (ψ p r)) :
    Map ψ (τ.restrictMod N) (σ.restrictMod M) where
  stalk p := {
    toFun := u p
    map_add' := map_add (u p)
    map_smul' := fun r x ↦ by
      let y := τ.restrictStalk N (f p) x
      change u p (τ (f p) r • y) = σ p (ψ p r) • u p y
      rw [LinearMap.map_smulₛₗ, h] }
  good := u.good

lemma restrictBoth_apply (u : Map φ N M)
    (τ : S'.Hom S) (σ : R'.Hom R) (ψ : RingSh.Map f S' R')
    (h : ∀ p r, φ p (τ (f p) r) = σ p (ψ p r))
    (p : X.pt) (x : τ.restrictMod N (f p)) :
    σ.restrictStalk M p (u.restrictBoth τ σ ψ h p x) =
      u p (τ.restrictStalk N (f p) x) := rfl

end ModSh.Map

namespace RingSh.Map

abbrev toSheets (φ : Map f S R) : (f.pullSheets S.sheets).Hom R.sheets :=
  ⟨_, φ.good⟩

/-- A ring map as module map. -/
def toMod (φ : Map f S R) : ModSh.Map φ S.self R.self where
  stalk p := {
    __ := φ p
    map_smul' := map_mul (φ p) }
  good := φ.good

lemma toMod_apply (φ : Map f S R) (p : X.pt) (r : S (f p)) :
    φ.toMod p r = φ p r := rfl

end RingSh.Map

end OAI.NumberTheory.Transcendence
