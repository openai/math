module

public import OAI.NumberTheory.Transcendence.Geo.Log.Prelog
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Groupification API and full (inverse units) pre-logs

* `P.G` groupification of the monoid of a pre-log `P`, using
  Mathlib's Grothendieck group
* `P.ι` canonical map
* `P.gLift` universal property
* `invUnits f` full pre-log structure for a ring map `f`: all
  elements sent to units.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Prelog
open Function

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (P : Prelog A) {Q : Prelog B} {S : Prelog C}
variable {H : Type*} [CommGroup H]

open Algebra

public def groupData : Σ G : Type _, CommGroup G := ⟨GrothendieckGroup P.M, inferInstance⟩

/-- Groupification of the monoid of a pre-log. -/
@[expose] public def G := P.groupData.1

public instance : CommGroup P.G := P.groupData.2

/-- Canonical map to the groupification. -/
public def ι : P.M →* P.G := GrothendieckGroup.of

public lemma ι_injective [IsCancelMul P.M] : Injective P.ι :=
  GrothendieckGroup.of_injective

/-- Universal property. -/
public def gLift : (P.M →* H) ≃ (P.G →* H) := GrothendieckGroup.lift

@[simp] public lemma gLift_ι (f : P.M →* H) (x) : P.gLift f (P.ι x) = f x :=
  DFunLike.congr_fun ((P.gLift).symm_apply_apply f) x

public lemma gLift_symm (f : P.G →* H) : P.gLift.symm f = f.comp P.ι := by exact rfl

public lemma ι_surj (x : P.G) : ∃ a b, x = P.ι a / P.ι b := by
  obtain ⟨y,h⟩ := (Localization.monoidOf (⊤ : Submonoid P.M)).surj x
  exact ⟨y.1,y.2,eq_div_iff_mul_eq'.mpr h⟩

public lemma ι_eq {x y : P.M} : P.ι x = P.ι y ↔ ∃ c, c*x = c*y :=
  (Localization.monoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c,h⟩ => ⟨c,h⟩, fun ⟨c,h⟩ => ⟨⟨c,trivial⟩,h⟩⟩

public lemma gLift_ext {f g : P.G →* H} (h : ∀ m, f (P.ι m) = g (P.ι m)) : f = g :=
  P.gLift.symm.injective (MonoidHom.ext h)

@[expose] public section

@[simp] lemma gLift_ι_self : P.gLift P.ι = MonoidHom.id P.G :=
  P.gLift_ext fun _ => P.gLift_ι ..

lemma gLift_injective (f : P.M →* H) (h : Injective f) : Injective (P.gLift f) := by
  intro x y e
  obtain ⟨a,b,hx⟩ := P.ι_surj (x/y)
  rw [← div_eq_one, ← map_div, hx, map_div, gLift_ι, gLift_ι, div_eq_one] at e
  rw [← div_eq_one, hx, h e, div_self']

variable {P} {f : A →+* B} {g : B →+* C}

namespace Hom

/-- Induced map of groupifications. -/
def gMap (φ : P.Hom Q f) : P.G →* Q.G := P.gLift (Q.ι.comp φ.map)

@[simp] lemma gMap_ι (φ : P.Hom Q f) (m) : φ.gMap (P.ι m) = Q.ι (φ.map m) :=
  P.gLift_ι (Q.ι.comp φ.map) m

@[simp] lemma id_gMap : (id P).gMap = MonoidHom.id P.G := gLift_ι_self _

lemma comp_gMap (ψ : Q.Hom S g) (φ : P.Hom Q f) :
    (ψ.comp φ).gMap = ψ.gMap.comp φ.gMap :=
  P.gLift_ext (fun _ => by simp)

@[simp] lemma ofEq_gMap (φ : P.Hom Q f) {f'} (h : f = f') : (φ.ofEq h).gMap = φ.gMap := rfl

lemma gMap_injective (φ : P.Hom Q f) [IsCancelMul Q.M]
    (h : Injective φ.map) : Injective φ.gMap :=
  P.gLift_injective _ (Q.ι_injective.comp h)

lemma gMap_surjective (φ : P.Hom Q f) (h : Surjective φ.map) :
    Surjective φ.gMap := by
  intro y
  obtain ⟨a,b,rfl⟩ := Q.ι_surj y
  obtain ⟨a,rfl⟩ := h a
  obtain ⟨b,rfl⟩ := h b
  exact ⟨P.ι a / P.ι b, by simp⟩

end Hom

def IsLog.gUnit (h : P.IsLog) : Aˣ →* P.G := P.ι.comp h.unit

lemma IsLog.gUnit_injective [IsCancelMul P.M] (h : P.IsLog) :
    Injective h.gUnit :=
  P.ι_injective.comp (fun u v e => Units.ext ((h.α_unit u).symm.trans
    ((congrArg P.α e).trans (h.α_unit v))))

lemma Hom.gMap_gUnit (φ : P.Hom Q f) (hp : P.IsLog) (hq : Q.IsLog) (u : Aˣ) :
    φ.gMap (hp.gUnit u) = hq.gUnit (Units.map f u) := by
  change φ.gMap (P.ι _) = Q.ι _
  rw [Hom.gMap_ι, φ.map_unit _ hq]

section

variable (f)

def invUnitsMonoid : Submonoid A where
  carrier := {x | IsUnit (f x)}
  one_mem' := by change IsUnit (f 1); simp
  mul_mem' := by intro x y hx hy; change IsUnit (f (x*y)); rw [map_mul]; exact IsUnit.mul hx hy

/-- The pre-log consisting of elements mapping to units. -/
abbrev invUnits : Prelog A := submonoid (invUnitsMonoid f)

lemma invUnits_isLog : (invUnits f).IsLog :=
  submonoid_isLog (fun u => u.isUnit.map f)

lemma invUnits_injective : Injective (invUnits f).α := Subtype.val_injective

lemma invUnits_unit (x : (invUnits f).M) : IsUnit (f ((invUnits f).α x)) := x.property

end

section

variable (P f) (hu : ∀ m, IsUnit (f (P.α m)))

def toUnits : P.Hom (units B) f :=
  .ofInj (fun m => (hu m).unit) (fun m => (hu m).unit_spec) Units.val_injective

lemma toUnits_injective (hi : Injective (fun m => f (P.α m))) :
    Injective (P.toUnits f hu).map :=
  fun x y e => hi ((hu x).unit_spec.symm.trans
    ((congrArg Units.val e).trans (hu y).unit_spec))

/-- If a ring map sends all log values to units, extend to groupifications. -/
def gToUnits : P.G →* Bˣ := P.gLift (P.toUnits f hu).map

@[simp] lemma gToUnits_ι (m) : P.gToUnits f hu (P.ι m) = (hu m).unit := P.gLift_ι _ _

lemma gToUnits_injective (hi : Injective (fun m => f (P.α m))) :
    Injective (P.gToUnits f hu) :=
  P.gLift_injective _ (P.toUnits_injective f hu hi)

lemma gToUnits_gUnit (hp : P.IsLog) (u : Aˣ) :
    P.gToUnits f hu (hp.gUnit u) = Units.map f u := by
  change P.gToUnits f hu (P.ι _) = _
  exact Units.ext (by simp)

variable {B' : Type*} [CommRing B']

lemma gToUnits_natural {a : A →+* C} (φ : P.Hom S a) (f' : C →+* B') (b : B →+* B')
    (hu' : ∀ n, IsUnit (f' (S.α n))) (h : ∀ x, f' (a x) = b (f x)) (x) :
    S.gToUnits f' hu' (φ.gMap x) = Units.map b (P.gToUnits f hu x) := by
  obtain ⟨x,y,rfl⟩ := P.ι_surj x
  simp only [map_div, Hom.gMap_ι, gToUnits_ι]
  congr 1 <;> exact Units.ext (by simp [h])

end

lemma invUnits_cancel (hi : Injective f) : IsCancelMul (invUnits f).M :=
  Injective.isCancelMul _ ((invUnits f).toUnits_injective f
    (invUnits_unit f) (hi.comp (invUnits_injective f))) (map_mul _)

def toInvUnits (f : A →+* B) (g : B →+* C)
    (h : ∀ m, IsUnit (g (f (P.α m)))) : P.Hom (invUnits g) f :=
  .ofInj (fun m => ⟨_,h m⟩) (fun _ => rfl) (invUnits_injective g)

def invUnitsMap {D : Type*} [CommRing D] (f : A →+* B) (g : C →+* D)
    (a : A →+* C) (b : B →+* D) (h : ∀ x, g (a x) = b (f x)) :
    (invUnits f).Hom (invUnits g) a :=
  toInvUnits a g (fun m => by rw [h]; exact (invUnits_unit f m).map b)

variable (f)

theorem invUnits_gToUnits_bijective (hi : Injective f)
    (hs : ∀ u : Bˣ, ∃ x y, IsUnit (f y) ∧ f x = u * f y) :
    Bijective ((invUnits f).gToUnits f (invUnits_unit f)) := by
  refine ⟨(invUnits f).gToUnits_injective f _ (hi.comp (invUnits_injective f)), ?_⟩
  intro u
  obtain ⟨x,y,hy,h⟩ := hs u
  have hx : IsUnit (f x) := by rw [h]; exact u.isUnit.mul hy
  refine ⟨(invUnits f).ι ⟨x,hx⟩ / (invUnits f).ι ⟨y,hy⟩,?_⟩
  rw [map_div, gToUnits_ι, gToUnits_ι, eq_comm, eq_div_iff_mul_eq']
  exact Units.ext h.symm

end

end OAI.NumberTheory.Transcendence.Prelog
