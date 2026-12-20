module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

/-!
# Realification, hot

Core of the hot link. We track all HX lattice comparisons at finite depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}

section
variable {X Y : H.Obj}

/-- A free bar of given depth and bounded density. -/
def Bar (B : G.R) (X : H.Obj) : Prop := ∃ m, X.Free B m ∧ m ≼ 1

/-- An HX subobject determined at finite depth. -/
def Brief (U : X.Sub) : Prop := ∃ d : G.R, 0 ≤ d ∧ d ≼ 1 ∧ X.rollIm d ≤ U

variable {U V : X.Sub}

theorem Brief.mono (h : Brief U) (e : U ≤ V) : Brief V := by
  obtain ⟨d,hd,sd,k⟩ := h
  exact ⟨d,hd,sd,k.trans e⟩

theorem brief_top : Brief (⊤ : X.Sub) := ⟨0,le_rfl,by trop,le_top⟩

theorem brief_rollIm (X : H.Obj) {d : G.R} (hd : d ≼ 1) : Brief (X.rollIm d) :=
  ⟨max d 0, le_max_right .., by trop, X.rollIm_anti (le_max_left ..)⟩


theorem Brief.inf (h : Brief U) (k : Brief V) : Brief (U ⊓ V) := by
  obtain ⟨d,hd,sd,u⟩ := h
  obtain ⟨e,he,se,v⟩ := k
  exact ⟨max d e,by trop,by trop,le_inf ((X.rollIm_anti (le_max_left ..)).trans u)
    ((X.rollIm_anti (le_max_right ..)).trans v)⟩

theorem Brief.roll (h : Brief U) {d : G.R} (hd : d ≼ 1) : Brief (U.roll d) := by
  rcases le_total d 0 with le|le
  · rwa [U.roll_nonpos le]
  obtain ⟨e,he,se,u⟩ := h
  refine ⟨e+d,by trop,by trop,?_⟩
  unfold HX.Obj.rollIm
  rw [← HX.Obj.Sub.roll_roll _ he le]
  exact HX.Obj.Sub.roll_mono d u

theorem Brief.preimage (h : Brief U) (f : Y ⟶ₕ X) : Brief (f.preimage U) := by
  obtain ⟨d,hd,sd,u⟩ := h
  refine ⟨d,hd,sd,?_⟩
  intro s x hx
  exact HX.Hom.mem_preimage.mpr (u (f.apply_mem_rollIm hx))

end
/-- Lattice-level realification of free HX bars of a fixed depth.
`read` is the local leak observable to be read by standard part. -/
structure Heat (H : HX G κ) [H.Rolls] (B : G.R)
    (read : ∀ X : H.Obj, X.Sub → X.Sub → G.R) (M : D.Motion) where
  loc (X : H.Obj) : Bar B X → Tower M
  lat {X : H.Obj} (h) : X.Sub → (loc X h).Lat
  map {X Y} (h k) : (X ⟶ₕ Y) → (loc X h ⟶ₜ loc Y k)

  map_id {X} (h) : map h h (HX.Hom.id X) = (loc X h).id
  map_add {X Y} (h k) (f g : X ⟶ₕ Y) :
    map h k (f + g) = map h k f + map h k g
  map_comp {X Y Z} (h k l) (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    map h l (g.comp f) = (map k l g).comp (map h k f)
  inf {X} (h : Bar B X) {U V} : Brief U → Brief V →
    lat h (U ⊓ V) = lat h U ⊓ lat h V
  sup {X} (h : Bar B X) {U V} : Brief U → Brief V →
    lat h (U ⊔ V) = lat h U ⊔ lat h V
  roll {X} (h : Bar B X) {U : X.Sub} (d : ℝ) : Brief U → 0 ≤ d →
    lat h (U.roll (G.ofReal d)) = (lat h U).down d
  preimage {X Y} (h k) (f : X ⟶ₕ Y) {V} : Brief V →
    ∀ z, z ∈ lat h (f.preimage V) ↔ z ∈ lat h ⊤ ∧ map h k f z ∈ lat k V
  image {X Y} (h k) (f : X ⟶ₕ Y) {U V} : Brief U → Brief V →
    (lat k (f.image U ⊔ V)).sg = ((lat h U).sg.map (map h k f).toAdd ⊔ (lat k V).sg)
  measure {X} (h : Bar B X) {U V} : Brief U → Brief V →
    HasSt (read X U V) (gap (lat h U) (lat h V))


namespace Heat
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  (P : Heat H B read M)

structure Link (X : H.Obj) (x : Tower M) where
  bar : Bar B X
  iso : P.loc X bar ≅ₜ x

def root (X) (h) : P.Link X (P.loc X h) := ⟨h, .refl _⟩

namespace Link
variable {P} {X Y : H.Obj} {x y : Tower M}
  (l : P.Link X x) (m : P.Link Y y)

def lat (U : X.Sub) : x.Lat := l.iso.lat (P.lat l.bar U)

/-- The HX top lattice. -/
def base : x.Lat := l.lat ⊤

def map (f : X ⟶ₕ Y) : x ⟶ₜ y :=
  m.iso.hom.comp ((P.map l.bar m.bar f).comp l.iso.inv)

/-- Witness that a Tower subobject models a free HX subobject, including its intersections. -/
def Models (R : X.Sub) (r : x.Sub) : Prop :=
  ∀ {U V}, Brief U → Brief V →
    (l.lat (R ⊓ U ⊔ V)).sg = r.sg ⊓ (l.lat U).sg ⊔ (l.lat V).sg

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
