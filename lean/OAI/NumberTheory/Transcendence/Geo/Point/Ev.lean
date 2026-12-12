module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Raw evaluation over arbitrary rings

For `x : X.pt A`, `x.ev : X.Raw → A` evaluates raw functions whose pullback
has a value in the ring A. Arbitrary for other inputs. Use via:

* `raw_ev` exhibits the value for functions regular over the image
* `ev_map` naturality for regular functions
* `evHom`, `evGlobal` bundled ring homomorphisms on regular functions
* `ev_eq_eval` under regularity over local rings
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

namespace Scheme.pt

/-- Evaluation of raw functions, unspecified if the pullback has no value in A.
For local rings `eval` is preferred. -/
def ev (x : X.pt A) (s : X.Raw) : A :=
  Function.invFun Sp.raw (x.hom.rawMap s)

lemma ev_of_raw (x : X.pt A) {s : X.Raw} {a : A}
    (ha : Sp.raw a = x.hom.rawMap s) :
    x.ev s = a := by
  rw [ev, ← ha]
  exact Function.leftInverse_invFun Sp.raw_injective a

lemma raw_ev (x : X.pt A) {s : X.Raw} (hs : X.RegOn (Set.range x.hom) s) :
    Sp.raw (x.ev s) = x.hom.rawMap s := by
  have : (Sp A).RegOn Set.univ (x.hom.rawMap s) :=
    fun i _ => (hs _ (Set.mem_range_self i)).map _ _
  obtain ⟨a,ha⟩ := Sp.exists_raw _ this
  rwa [x.ev_of_raw ha]

lemma ev_congr (x : X.pt A) {s t : X.Raw}
    (h : ∀ i, s (x.hom i) = t (x.hom i)) : x.ev s = x.ev t := by
  have : x.hom.rawMap s = x.hom.rawMap t := by
    funext i
    rw [Hom.rawMap_apply, Hom.rawMap_apply, h]
  rw [ev, this, ev]

lemma ev_pt (f : X ⟶ Y) (x : X.pt A) (s : Y.Raw) :
    (f.pt x).ev s = x.ev (f.rawMap s) := by
  rw [ev, hom_pt, Hom.comp_rawMap]; rfl

lemma ev_map (x : X.pt A) (f : A →+* B)
    {s : X.Raw} (hs : X.RegOn (Set.range x.hom) s) :
    (x.map f).ev s = f (x.ev s) := by
  apply ev_of_raw
  rw [hom_map, Hom.comp_rawMap, RingHom.comp_apply, ← raw_ev x hs]
  simpa [Hom.spCoord_def] using
    (Hom.spCoord_comp_map (𝟙 (Sp B)) f (x.ev s)).symm

lemma ev_eq_eval [IsLocalRing A] (x : X.pt A)
    {s : X.Raw} (hs : X.RegAt x.support s) :
    x.ev s = x.eval s := by
  obtain ⟨U,hU,h⟩ := hs.exists_regOn
  have e := raw_ev x (h.mono (by
    rintro _ ⟨i,rfl⟩
    exact (x.specializes_support i).mem_open U.isOpen hU))
  simpa [← eval_pt,pt_hom_id] using congrArg (Sp.pt (RingHom.id A)).eval e

variable {U : Set X}

/-- Evaluation homomorphism on raw functions regular over the image of a point. -/
def evHom (x : X.pt A) (hx : Set.range x.hom ⊆ U) :
    X.regOnSubring U →+* A where
  toFun s := x.ev s
  map_zero' := x.ev_of_raw (by simp)
  map_one' := x.ev_of_raw (by simp)
  map_add' s t := x.ev_of_raw (by
    rw [map_add, raw_ev x (RegOn.mono s.prop hx), raw_ev x (RegOn.mono t.prop hx)]
    simp)
  map_mul' s t := x.ev_of_raw (by
    rw [map_mul, raw_ev x (RegOn.mono s.prop hx), raw_ev x (RegOn.mono t.prop hx)]
    simp)

/-- Evaluation at globally regular raw functions. -/
def evGlobal (x : X.pt A) : X.regOnSubring Set.univ →+* A :=
  x.evHom (Set.subset_univ _)

lemma evGlobal_apply (x : X.pt A) (s : X.regOnSubring Set.univ) :
    x.evGlobal s = x.ev s := rfl

lemma evGlobal_map (x : X.pt A) (f : A →+* B) :
    (x.map f).evGlobal = f.comp x.evGlobal :=
  RingHom.ext fun s => ev_map x f (RegOn.mono s.prop (Set.subset_univ _))

lemma ev_raw (x : (Sp B).pt A) (b : B) :
    x.ev (Sp.raw b) = x.toRingHom b := by
  have e (f : B →+* A) : (Sp.pt f).ev (Sp.raw b) = f b := by
    apply ev_of_raw
    simpa [Hom.spCoord_def, Sp.hom_pt] using (Hom.spCoord_comp_map (𝟙 (Sp A)) f b).symm
  rw [← Sp.pt_toRingHom x, e, Sp.toRingHom_pt]

lemma ev_spCoord (x : X.pt A) (f : X ⟶ Sp B) (b : B) :
    x.ev (f.spCoord b) = (f.pt x).toRingHom b := by
  rw [Hom.spCoord_def, ← ev_pt, ev_raw]

end Scheme.pt

namespace Scheme

/-- Global sections as globally regular raw functions. -/
def globalRawEquiv (X : Scheme.{u}) : Γ(X, ⊤) ≃+* X.regOnSubring Set.univ :=
  RingEquiv.ofBijective (X.toSpecΓ.spCoord.codRestrict (X.regOnSubring Set.univ)
    (fun s x _ => X.toSpecΓ.regAt_spCoord s x))
    ⟨by
      intro s t h
      have e : X.toSpecΓ.spCoord s = X.toSpecΓ.spCoord t := congrArg Subtype.val h
      apply X.germOs_ext
      intro x _
      rw [← Hom.spCoord_toSpecΓ, ← Hom.spCoord_toSpecΓ, e],
      by
      intro s
      obtain ⟨t,ht⟩ := RegOn.exists_section (U := ⊤) s.prop
      exact ⟨t, Subtype.ext (funext fun x => (Hom.spCoord_toSpecΓ t x).trans (ht x trivial))⟩⟩

lemma globalRawEquiv_apply (X : Scheme.{u}) (s : Γ(X, ⊤)) :
    (X.globalRawEquiv s).val = X.toSpecΓ.spCoord s := rfl

namespace pt

lemma evGlobal_equiv (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evGlobal (X.globalRawEquiv s) = (X.toSpecΓ.pt x).toRingHom s :=
  ev_spCoord ..

variable [IsAffine X]

lemma evGlobal_bijective : Function.Bijective (evGlobal (X := X) (A := A)) := by
  constructor
  · intro x y h
    exact X.toSpecΓ.pt_injective (Sp.ptEquiv.injective (RingHom.ext fun s =>
      show (X.toSpecΓ.pt x).toRingHom s = (X.toSpecΓ.pt y).toRingHom s from by
        rw [← evGlobal_equiv, ← evGlobal_equiv, h]))
  · intro f
    refine ⟨(inv X.toSpecΓ).pt (Sp.pt (f.comp X.globalRawEquiv.toRingHom)), RingHom.ext fun s => ?_⟩
    obtain ⟨s,rfl⟩ := X.globalRawEquiv.surjective s
    rw [evGlobal_equiv, ← pt_comp, IsIso.inv_hom_id, pt_id, Sp.toRingHom_pt]
    rfl

/-- Affine scheme points as homomorphisms from regular raw functions. -/
def equivEvGlobal : X.pt A ≃ (X.regOnSubring Set.univ →+* A) :=
  Equiv.ofBijective evGlobal evGlobal_bijective

end Scheme.pt

end AlgebraicGeometry
