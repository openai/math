module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.BC
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Coact

/-!
# Pullback modules

We show existence of `IsBC` maps using the coaction construction.
In fact there is a module sheaf structure on *any* family of
base-changed modules. We get in particular `φ.pullMod N`, with
`φ.unitMod N` the `IsBC` map.

This also gives the converse universal property result: a universal
map is `IsBC`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function Site

universe u v w

namespace RingSh.Map

/-- A choice of base-changed module. -/
structure BCModel {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (M : Type*) [AddCommGroup M] [Module R M] where
  carrier : Type w
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module S carrier]
  unitMap : M →ₛₗ[σ] carrier
  isBC : IsBC σ unitMap

attribute [instance] BCModel.instAddCommGroup BCModel.instModule

namespace BCModel

def tensor {R : Type*} {S : Type u} [CommRing R] [CommRing S]
    (σ : R →+* S) (M : Type v) [AddCommGroup M] [Module R M] :
    BCModel.{max u v} σ M :=
  letI := σ.toAlgebra
  have h : IsBC σ (TensorProduct.mk R S M 1) := IsBC.tensor R S M
  { carrier := TensorProduct R S M
    unitMap := h.linearMap
    isBC := h }

end BCModel

variable {X : Site} {Y : Site}
  {R : RingSh X} {S : RingSh Y}
  {f : Geom X Y}

namespace Pull

variable (φ : Map f S R) (N : ModSh S) (m : ∀ p, BCModel (φ p) (N (f p)))

/-- Would-be coaction on the images of N. -/
def onGenerators (p : X.pt) :
    N (f p) →ₛₗ[(R.coact p).comp (φ p)] G (fun q ↦ (m q).carrier) p where
  toFun x := f.gOverLinear (fun q ↦ (m q).unitMap) (N.coact (f p) x)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' r x := by
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, RingHom.comp_apply,
      φ.coact]
    rfl

def delta (p : X.pt) : (m p).carrier →ₛₗ[R.coact p] G (fun q ↦ (m q).carrier) p :=
  (m p).isBC.liftₛₗ _ (onGenerators φ N m p)

lemma delta_unitMap (p : X.pt) (x : N (f p)) :
    delta φ N m p ((m p).unitMap x) =
      G.map (fun q ↦ (m q).unitMap) ((f.pullSheets N.sheets).coact p x) := by
  rw [delta, IsBC.liftₛₗ_apply, Geom.coact_pull]
  rfl

lemma coaction : G.IsCoaction (fun p ↦ delta φ N m p) :=
  ModSh.isCoaction_of_map_span _ (f.pullSheets N.sheets) _
    (delta_unitMap φ N m) (fun p ↦ (m p).isBC.span_range)

abbrev moduleSheaf : ModSh R :=
  ModSh.ofCoact _ (coaction φ N m)

def unitMap : ModSh.Map φ N (moduleSheaf φ N m) where
  stalk p := (m p).unitMap
  good := (Sheets.map_iff_coact ..).mpr (by
    intro p x
    rw [← ModSh.coact_apply]
    unfold moduleSheaf
    rw [ModSh.coact_ofCoact]
    exact delta_unitMap φ N m p x)

lemma isBC_unitMap : (unitMap φ N m).IsBC :=
  fun p ↦ (m p).isBC

end Pull

variable (φ : Map f S R)

/-- Pullback module. -/
def pullMod (N : ModSh S) : ModSh R :=
  Pull.moduleSheaf φ N fun _ ↦ BCModel.tensor _ _

def unitMod (N : ModSh S) : ModSh.Map φ N (φ.pullMod N) :=
  Pull.unitMap φ N fun _ ↦ BCModel.tensor _ _

lemma isBC_unitMod (N : ModSh S) : (φ.unitMod N).IsBC :=
  Pull.isBC_unitMap φ N fun _ ↦ BCModel.tensor _ _

variable {N : ModSh S} {N' : ModSh S}

def pullHom (u : N.Hom N') : (φ.pullMod N).Hom (φ.pullMod N') :=
  (φ.isBC_unitMod N).baseChange (φ.unitMod N') u

lemma pullHom_unitMod (u : N.Hom N') (p : X.pt) (x : N (f p)) :
    φ.pullHom u p (φ.unitMod N p x) = φ.unitMod N' p (u (f p) x) :=
  (φ.isBC_unitMod N).baseChange_apply _ _ p x

lemma pullHom_id (N : ModSh S) :
    φ.pullHom (ModSh.Hom.id N) = ModSh.Hom.id _ :=
  (φ.isBC_unitMod N).baseChange_id

lemma pullHom_comp {N'' : ModSh S} (v : N'.Hom N'') (u : N.Hom N') :
    φ.pullHom (v.comp u) = (φ.pullHom v).comp (φ.pullHom u) :=
  (φ.isBC_unitMod N).baseChange_comp (φ.isBC_unitMod N') _ v u

end RingSh.Map

namespace ModSh.Map

variable {X : Site} {Y : Site} {R : RingSh X} {S : RingSh Y}
  {M : ModSh R} {N : ModSh S} {f : Geom X Y}
  {φ : RingSh.Map f S R}
  (u : Map φ N M)

def fromPull : (φ.pullMod N).Hom M :=
  (φ.isBC_unitMod N).lift u

lemma fromPull_unitMod (p : X.pt) (x : N (f p)) :
    u.fromPull p (φ.unitMod N p x) = u p x :=
  (φ.isBC_unitMod N).lift_apply u p x

lemma isBC_iff_bijective_fromPull :
    u.IsBC ↔ ∀ p, Bijective (u.fromPull p) :=
  (φ.isBC_unitMod N).iff_lift_bijective u

/-- Conversely, a morphism with the universal property exhibits the
pullback. Only need the test objects `M` and `φ.pullMod N`. -/
lemma isBC_of_postcomp
    (hi : Injective (fun v : M.Hom M ↦ u.postcomp v))
    (hs : Surjective (fun v : M.Hom (φ.pullMod N) ↦ u.postcomp v)) :
    u.IsBC := by
  obtain ⟨v, hv⟩ := hs (φ.unitMod N)
  have he (p : X.pt) (x) : v p (u p x) = φ.unitMod N p x :=
    congrArg (fun w : Map φ N (φ.pullMod N) ↦ w p x) hv
  have hl : v.comp u.fromPull = Hom.id _ :=
    (φ.isBC_unitMod N).ext_hom (by simp [fromPull_unitMod, he])
  have hr : u.fromPull.comp v = Hom.id _ :=
    hi (by ext; simp [he, fromPull_unitMod])
  rw [isBC_iff_bijective_fromPull]
  intro p
  exact bijective_iff_has_inverse.mpr ⟨v p,
    fun x ↦ congrArg (fun w : (φ.pullMod N).Hom (φ.pullMod N) ↦ w p x) hl,
    fun x ↦ congrArg (fun w : M.Hom M ↦ w p x) hr⟩

end ModSh.Map

end OAI.NumberTheory.Transcendence
