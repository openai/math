module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower

/-!
# Faces of a bundle

The skin of a bundle has cold and hot objects with reduction maps.
Adding reference lattices gives its face. There can be many bundles with
the same face (e.g. at different widths). Morphisms, their specializations,
and the reductions of cuts in mixed products can of course depend on more
than these data.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC
open Stage Stage.Obj Tower

variable {V : Type} {H : V → Stage}

structure Skin (C : Stage) (motion : ∀ v, (H v).Motion) where
  obj : C.Obj
  loc : ∀ v, Tower (motion v)
  red (v) : obj.Cut → (loc v).Sub
  red_mono (v) : Monotone (red v)

structure Contour (C : Stage) (motion : ∀ v, (H v).Motion) extends
    skin : Skin C motion where
  base (v) : (loc v).Lat

variable {C : Stage} {motion : ∀ v, (H v).Motion}
variable {ι : Type}

namespace Skin
variable (F : Skin C motion)

abbrev Bases := ∀ v, (F.loc v).Lat

abbrev subBases (R : ∀ v, (F.loc v).Sub) (L : F.Bases) :
    ∀ v, (R v).sub.Lat := fun v => (R v).subLat (L v)

@[implicit_reducible]
def subWith (U : F.obj.Cut) (R : ∀ v, (F.loc v).Sub) (h : ∀ v, R v = F.red v U) :
    Skin C motion where
  obj := U.sub
  loc v := (R v).sub

  red v X := (R v).subSub (F.red v (U.incl.map X))
    (by rw [h]; exact F.red_mono v (by simpa using U.incl.map_mono (le_top (a:=X))))
  red_mono v _ _ hl _ hx := F.red_mono v (U.incl.map_mono hl) hx

abbrev sub (U : F.obj.Cut) := F.subWith U _ (fun _ => rfl)

@[implicit_reducible]
def quot (U : F.obj.Cut) : Skin C motion where
  obj := U.quot
  loc v := (F.red v U).quot
  red v X := (F.red v U).quotSub (F.red v (U.proj.comap X))
    (F.red_mono v (by simpa using U.proj.comap_mono (bot_le (a:=X))))
  red_mono v _ _ hl :=
    AddSubgroup.map_mono (F.red_mono v (U.proj.comap_mono hl))

abbrev spanSub (D N : F.obj.Cut) (h : D ≤ N) (v) : ((F.quot D).loc v).Sub :=
  (F.red v D).quotSub (F.red v N) (F.red_mono v h)

theorem spanSub_eq (D N : F.obj.Cut) (h : D ≤ N) (v) :
    F.spanSub D N h v = (F.quot D).red v (D.proj.map N) := by
  simp only [quot, spanSub, Obj.Hom.comap_map, Cut.ker_proj]
  simp [h]

@[implicit_reducible]
def interval (D N : F.obj.Cut) (h : D ≤ N) : Skin C motion :=
  (F.quot D).subWith _ _ (F.spanSub_eq D N h)

abbrev quotBases (U : F.obj.Cut) (L : F.Bases) : (F.quot U).Bases :=
  fun v => (F.red v U).quotLat (L v)


end Skin

namespace Contour
variable (F : Contour C motion)

@[implicit_reducible]
def reset (L : F.Bases) : Contour C motion := ⟨F.skin,L⟩

@[implicit_reducible]
def subWith (U : F.obj.Cut) (R : ∀ v, (F.loc v).Sub) (h : ∀ v, R v = F.red v U) :
    Contour C motion :=
  ⟨F.skin.subWith U R h,F.subBases R F.base⟩

abbrev sub (U : F.obj.Cut) := F.subWith U _ (fun _ => rfl)

@[implicit_reducible]
def quot (U : F.obj.Cut) : Contour C motion :=
  ⟨F.skin.quot U,F.quotBases U F.base⟩

@[implicit_reducible]
def interval (D N : F.obj.Cut) (h : D ≤ N) : Contour C motion :=
  (F.quot D).subWith _ _ (F.spanSub_eq D N h)

/-- Window object in a standard position (identified with any translate up to
semilinear isomorphism). -/
@[implicit_reducible]
def bar (v) (d) := (F.base v).window ((F.base v).down d)

def trace (v) (d) (U : F.obj.Cut) : (F.bar v d).Cut :=
  (F.red v U).cut _ _

/-- Identification of all the data of a face. -/
structure Iso (G : Contour C motion) where
  cold : F.obj ≅ₒ G.obj
  hot v : F.loc v ≅ₜ G.loc v
  red (v) (U) (x) :
    (hot v).hom x ∈ G.red v (cold.hom.map U) ↔ x ∈ F.red v U
  base (v) (x) : (hot v).hom x ∈ G.base v ↔ x ∈ F.base v

end Contour

end OAI.NumberTheory.ShaFiniteness.WC
