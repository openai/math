module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotients of sheaves of rings

For `R : RingSh` on a site presented by points:

* `R.IdealSh`: an ideal sheaf (= submodule sheaf of `R.self`).
* `I.quotientRing`, stalkwise quotient by such an ideal.
* `R.mod a`, quotient by a section; `R.mkMod a`, the quotient map.
* Functoriality along arbitrary geometric maps.

Stalks of quotients are reducibly the quotients of the stalks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RingSh

variable {X Y Z : Site} {R : RingSh X}

abbrev IdealSh (R : RingSh X) := R.self.Sub

namespace IdealSh

variable (I : R.IdealSh)

/-- Stalk of an ideal sheaf, as an ideal. -/
abbrev fiber (p : X.pt) : Ideal (R p) := I p

/-- Good multiplication on the quotient. -/
theorem good_mul_quotient :
    I.quotient.sheets.Map₂ I.quotient.sheets I.quotient.sheets
      (fun p => (· * · : R p ⧸ I.fiber p → _ → _)) :=
  Sheets.Map₂.of_surjective I.mkQ.good I.mkQ_surjective I.mkQ.good I.mkQ_surjective
    (fun _ _ _ hs ht => I.mkQ.good (R.good_mul hs ht))

@[implicit_reducible]
def quotientRingAux : RingSh X where
  stalk p := R p ⧸ I.fiber p
  sheets := I.quotient.sheets
  good_zero := I.quotient.good_zero
  good_add := I.quotient.good_add
  good_neg := I.quotient.good_neg
  good_one := I.mkQ.good R.good_one
  good_mul h g := I.good_mul_quotient h g

/-- Quotient ring sheaf by an ideal sheaf (underlying quotient
as modules `ModSh.Sub.quotient`). -/
abbrev quotientRing : RingSh X :=
  { I.quotientRingAux with
    stalk := fun p => R p ⧸ I.fiber p
    instCommRing := fun _ => inferInstance }

def mkQuotient : R.Hom I.quotientRing where
  stalk p := Ideal.Quotient.mk (I.fiber p)
  good := I.mkQ.good

theorem mkQuotient_stalk (p : X.pt) :
    I.mkQuotient p = Ideal.Quotient.mk (I.fiber p) := rfl

theorem mkQuotient_surjective (p : X.pt) : Function.Surjective (I.mkQuotient p) :=
  Ideal.Quotient.mk_surjective

theorem mkQuotient_raw_surjective : Function.Surjective I.mkQuotient.rawMap := fun s =>
  let ⟨t,h⟩ := Classical.axiomOfChoice (fun p => I.mkQuotient_surjective p (s p))
  ⟨t, funext h⟩

theorem mkQuotient_eq_zero (p : X.pt) (a : R p) : I.mkQuotient p a = 0 ↔ a ∈ I.fiber p :=
  Ideal.Quotient.eq_zero_iff_mem

theorem ext_quotient {f : Geom Y X} {S : RingSh Y} {φ ψ : Map f I.quotientRing S}
    (h : ∀ p x, φ p (I.mkQuotient _ x) = ψ p (I.mkQuotient _ x)) :
    φ = ψ := by
  refine Map.ext (funext fun p => ?_)
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := I.mkQuotient_surjective _ y
  exact h p x

end IdealSh

section quotient

variable {S : RingSh Y} {T : RingSh Z} {f : Geom Y X} {g : Geom Z Y}

namespace Map

variable (φ : Map f R S) (I : R.IdealSh) (J : S.IdealSh)

/-- Descend to the quotient. -/
def liftQuotient (h : ∀ p, I.fiber (f p) ≤ RingHom.ker (φ p)) :
    Map f I.quotientRing S where
  stalk p := Ideal.Quotient.lift _ (φ p) (fun _ hx => h p hx)
  good := (f.pull_map I.mkQuotient.good).of_surjective (fun p => I.mkQuotient_surjective (f p))
    φ.good

@[simp] theorem liftQuotient_mk (h) (p : Y.pt) (x : R (f p)) :
    φ.liftQuotient I h p (I.mkQuotient _ x) = φ p x := rfl

/-- Stalkwise compatibility of ideal sheaves under a geometric map. -/
def MapsIdeal : Prop := ∀ p, I.fiber (f p) ≤ (J.fiber p).comap (φ p)

/-- Functoriality of quotient ring sheaves. -/
def quotientMap (h : φ.MapsIdeal I J) : Map f I.quotientRing J.quotientRing where
  stalk p := Ideal.quotientMap _ (φ p) (h p)
  good := (f.pull_map I.mkQuotient.good).of_surjective (fun p => I.mkQuotient_surjective (f p))
    (J.mkQuotient.good.comp φ.good)

theorem quotientMap_stalk (h) (p : Y.pt) :
    φ.quotientMap I J h p = Ideal.quotientMap _ (φ p) (h p) := rfl

@[simp] theorem quotientMap_mk (h) (p : Y.pt) (x : R (f p)) :
    φ.quotientMap I J h p (I.mkQuotient _ x) = J.mkQuotient p (φ p x) := rfl

@[simp] theorem quotientMap_raw_mk (h) (x : R.Raw) :
    (φ.quotientMap I J h).rawMap (I.mkQuotient.rawMap x) =
      J.mkQuotient.rawMap (φ.rawMap x) := rfl

theorem MapsIdeal.id : (id R).MapsIdeal I I := fun _ _ => _root_.id

@[simp] theorem quotientMap_id :
    (id R).quotientMap I I (.id I) = id I.quotientRing :=
  I.ext_quotient (fun _ _ => rfl)

variable {φ I J} {ψ : Map g S T} {K : T.IdealSh}

theorem MapsIdeal.comp (k : ψ.MapsIdeal J K) (h : φ.MapsIdeal I J) :
    (ψ.comp φ).MapsIdeal I K :=
  fun p _ hx => k p (h _ hx)

theorem comp_quotientMap (k : ψ.MapsIdeal J K) (h : φ.MapsIdeal I J) :
    (ψ.quotientMap J K k).comp (φ.quotientMap I J h) =
      (ψ.comp φ).quotientMap I K (k.comp h) :=
  I.ext_quotient (fun _ _ => rfl)

end Map

end quotient

section principal

variable (R) (a : R.Sections)

/-- Principal ideal of a global section. -/
abbrev principalIdeal : R.IdealSh where
  stalk p := Ideal.span {a p ()}
  isOpen :=
    (ModSh.Sub.span (M := R.self) (fun p => {a p ()})
      (a.map.open_range.congr fun _ _ =>
        ⟨fun ⟨_,h⟩ => h.symm, fun h => ⟨(), Eq.symm h⟩⟩)).isOpen

@[simp] theorem principalIdeal_fiber (p : X.pt) :
    (R.principalIdeal a).fiber p = Ideal.span {a p ()} := rfl

theorem principalIdeal_le (I : R.IdealSh) :
    R.principalIdeal a ≤ I ↔ ∀ p, a p () ∈ I.fiber p :=
  forall_congr' fun _ => Ideal.span_singleton_le_iff_mem _

/-- Quotient by principal ideal of a section. -/
abbrev mod : RingSh X := (R.principalIdeal a).quotientRing

def mkMod : R.Hom (R.mod a) := (R.principalIdeal a).mkQuotient

theorem mkMod_stalk (p : X.pt) :
    R.mkMod a p = Ideal.Quotient.mk (Ideal.span {a p ()}) := rfl

theorem mkMod_surjective (p : X.pt) :
    Function.Surjective (R.mkMod a p) :=
  (R.principalIdeal a).mkQuotient_surjective p

theorem mkMod_raw_surjective :
    Function.Surjective (R.mkMod a).rawMap :=
  (R.principalIdeal a).mkQuotient_raw_surjective

theorem mkMod_eq_zero (p : X.pt) (x : R p) :
    R.mkMod a p x = 0 ↔ a p () ∣ x :=
  ((R.principalIdeal a).mkQuotient_eq_zero _ _).trans Ideal.mem_span_singleton

@[simp] theorem mkMod_apply_self (p : X.pt) : R.mkMod a p (a p ()) = 0 :=
  (R.mkMod_eq_zero _ _ _).mpr dvd_rfl

@[simp] theorem mkMod_self : (R.mkMod a).sections a = 0 := by
  ext p
  exact R.mkMod_apply_self _ _

theorem mod_natCast (n : ℕ) (p : X.pt) : (n : R.mod n p) = 0 := by
  rw [← map_natCast (R.mkMod n p)]
  exact R.mkMod_apply_self n p

variable {S : RingSh Y} {f : Geom Y X}

theorem ext_mod {φ ψ : Map f (R.mod a) S}
    (h : ∀ p x, φ p (R.mkMod _ _ x) = ψ p (R.mkMod _ _ x)) :
    φ = ψ :=
  (R.principalIdeal a).ext_quotient h

end principal

namespace Map

variable {S : RingSh Y} {T : RingSh Z} {f : Geom Y X} {g : Geom Z Y}
variable (φ : Map f R S) (a : R.Sections) (b : S.Sections)

theorem mapsIdeal_principal_iff :
    φ.MapsIdeal (R.principalIdeal a) (S.principalIdeal b) ↔
      ∀ p, b p () ∣ φ p (a (f p) ()) :=
  forall_congr' fun _ =>
    (Ideal.span_singleton_le_iff_mem _).trans Ideal.mem_span_singleton

theorem mapsIdeal_principal (h : φ.sections a = b) :
    φ.MapsIdeal (R.principalIdeal a) (S.principalIdeal b) :=
  (φ.mapsIdeal_principal_iff _ _).mpr (by subst b; intro; exact dvd_rfl)

def liftMod (h : φ.sections a = 0) : Map f (R.mod a) S :=
  φ.liftQuotient _ fun p => (Ideal.span_singleton_le_iff_mem _).mpr
    (congrArg (fun s : S.Sections => s p ()) h)

@[simp] theorem liftMod_mk (h) (p : Y.pt) (x : R (f p)) :
    φ.liftMod a h p (R.mkMod _ _ x) = φ p x := rfl

def mapModDvd (h : ∀ p, b p () ∣ φ p (a (f p) ())) :
    Map f (R.mod a) (S.mod b) :=
  φ.quotientMap _ _ ((φ.mapsIdeal_principal_iff _ _).mpr h)

@[simp] theorem mapModDvd_mk (h) (p : Y.pt) (x : R (f p)) :
    φ.mapModDvd a b h p (R.mkMod _ _ x) = S.mkMod _ _ (φ p x) := rfl

def mapMod (h : φ.sections a = b) : Map f (R.mod a) (S.mod b) :=
  φ.quotientMap _ _ (φ.mapsIdeal_principal _ _ h)

@[simp] theorem mapMod_mk (h) (p : Y.pt) (x : R (f p)) :
    φ.mapMod a b h p (R.mkMod _ _ x) = S.mkMod _ _ (φ p x) := rfl

@[simp] theorem mapMod_raw_mk (h) (s : R.Raw) :
    (φ.mapMod a b h).rawMap ((R.mkMod _).rawMap s) =
      (S.mkMod _).rawMap (φ.rawMap s) := rfl

theorem mapMod_stalk (h) (p : Y.pt) :
    φ.mapMod a b h p = Ideal.quotientMap _ (φ p) (φ.mapsIdeal_principal _ _ h p) := rfl

@[simp] theorem mapMod_id : (id R).mapMod a a (by ext; rfl) = id (R.mod a) :=
  quotientMap_id _

theorem comp_mapMod (ψ : Map g S T) (c : T.Sections)
    (k : ψ.sections b = c) (h : φ.sections a = b) :
    (ψ.mapMod b c k).comp (φ.mapMod a b h) =
      (ψ.comp φ).mapMod a c (by subst c b; ext; rfl) :=
  R.ext_mod _ (fun _ _ => rfl)

/-- Functoriality modulo a natural number. -/
def mapModNat (n : ℕ) : Map f (R.mod n) (S.mod n) := φ.mapMod _ _ (map_natCast _ _)

@[simp] theorem mapModNat_mk (n : ℕ) (p : Y.pt) (x : R (f p)) :
    φ.mapModNat n p (R.mkMod _ _ x) = S.mkMod _ _ (φ p x) := rfl

@[simp] theorem mapModNat_raw_mk (n : ℕ) (s : R.Raw) :
    (φ.mapModNat n).rawMap ((R.mkMod _).rawMap s) =
      (S.mkMod _).rawMap (φ.rawMap s) := rfl

theorem mapModNat_stalk (n : ℕ) (p : Y.pt) :
    φ.mapModNat n p = Ideal.quotientMap (Ideal.span {(n : S p)}) (φ p)
      (φ.mapsIdeal_principal n n (map_natCast _ _) p) := rfl

@[simp] theorem mapModNat_id (n : ℕ) :
    (id R).mapModNat n = id (R.mod n) :=
  mapMod_id _

theorem comp_mapModNat (ψ : Map g S T) (n : ℕ) :
    (ψ.mapModNat n).comp (φ.mapModNat n) = (ψ.comp φ).mapModNat n :=
  φ.comp_mapMod _ _ ψ _ _ _

end Map

namespace Hom

variable {S : RingSh X} (φ : R.Hom S) (a : R.Sections) (b : S.Sections)

def liftMod (h : φ.sections a = 0) : (R.mod a).Hom S :=
  ((Map.ofId φ).liftMod a h).toId

@[simp] theorem liftMod_mk (h) (p : X.pt) (x : R p) :
    φ.liftMod a h p (R.mkMod _ _ x) = φ p x := rfl

def mapMod (h : φ.sections a = b) : (R.mod a).Hom (S.mod b) :=
  ((Map.ofId φ).mapMod a b h).toId

@[simp] theorem mapMod_mk (h) (p : X.pt) (x : R p) :
    φ.mapMod a b h p (R.mkMod _ _ x) = S.mkMod _ _ (φ p x) := rfl

def mapModNat (n : ℕ) : (R.mod n).Hom (S.mod n) := φ.mapMod _ _ (map_natCast _ _)

@[simp] theorem mapModNat_mk (n : ℕ) (p : X.pt) (x : R p) :
    φ.mapModNat n p (R.mkMod _ _ x) = S.mkMod _ _ (φ p x) := rfl

end Hom

section sections

variable (R) {A : Type*} [CommRing A] (f : A →+* R.Sections)

/-- Reduce a map into global sections modulo a parameter. -/
def sectionsMod (a : A) (b : R.Sections) (h : f a = b) :
    A ⧸ Ideal.span {a} →+* (R.mod b).Sections :=
  Ideal.Quotient.lift _ ((R.mkMod b).sections.comp f) <| by
    have e : Ideal.span {a} ≤ RingHom.ker ((R.mkMod b).sections.comp f) :=
      (Ideal.span_singleton_le_iff_mem _).mpr <| by
        rw [RingHom.mem_ker, RingHom.comp_apply, h, mkMod_self]
    exact fun _ ha => e ha

@[simp] theorem sectionsMod_mk (a b h) (x : A) :
    R.sectionsMod f a b h (Ideal.Quotient.mk _ x) =
      (R.mkMod b).sections (f x) := rfl

def sectionsModNat (n : ℕ) :
    A ⧸ Ideal.span {(n : A)} →+* (R.mod n).Sections :=
  R.sectionsMod f n n (map_natCast _ _)

@[simp] theorem sectionsModNat_mk (n : ℕ) (x : A) :
    R.sectionsModNat f n (Ideal.Quotient.mk _ x) =
      (R.mkMod n).sections (f x) := rfl

end sections

end OAI.NumberTheory.Transcendence.RingSh
