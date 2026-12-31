module

public import OAI.NumberTheory.Langlands.PPHom
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# pp pairs and free systems

Here a pp pair is a concise presentation by a cospan of arrows: preimage
of range. A system is called *free* if every predicate has such a presentation
(equivalently, it has no proper subsystem). The name is meant relative
to the inclusions holding in the system: a system is free if it's the free
system subject to its pp inclusions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.RawPP

variable {C : Ac} (S : RawPP C) {X Y Z : C}

/-- Predicate presented by a pair of arrows. -/
def ppair (f : Mor X Y) (g : Mor Z Y) : S.pred X :=
  S.pre f (S.map g ⊤)

/-- The predicate can be written as a pp pair. -/
def Presented (p : S.pred X) : Prop :=
  ∃ (Y Z : C) (f : Mor X Y) (g : Mor Z Y), S.ppair f g = p

theorem presented_ppair (f : Mor X Y) (g : Mor Z Y) :
    S.Presented (S.ppair f g) :=
  ⟨Y, Z, f, g, rfl⟩

/-- All predicates can be written as pp pairs. -/
def Free : Prop := ∀ {X} (p : S.pred X), S.Presented p

variable {S} {T : RawPP C}

@[simp]
theorem Hom.app_ppair (h : S.Hom T) (f : Mor X Y) (g : Mor Z Y) :
    h (S.ppair f g) = T.ppair f g := by
  simp only [ppair, Hom.app_pre, Hom.app_map, Hom.app_top]

theorem Presented.mapHom {p : S.pred X} (hp : S.Presented p) (h : S.Hom T) :
    T.Presented (h p) := by
  obtain ⟨_, _, f, g, rfl⟩ := hp
  rw [h.app_ppair]
  exact T.presented_ppair f g

theorem Presented.app_unique {p : S.pred X} (hp : S.Presented p) (h k : S.Hom T) :
    h p = k p := by
  obtain ⟨_, _, f, g, rfl⟩ := hp
  rw [h.app_ppair, k.app_ppair]

theorem Free.hom_unique (hS : S.Free) (h k : S.Hom T) :
    h = k :=
  Hom.ext (fun p => (hS p).app_unique h k)

theorem ppair_pull {D : Ac} (F : AF C D) (T : RawPP D) (f : Mor X Y) (g : Mor Z Y) :
    (T.pull F).ppair f g = T.ppair (F.map f) (F.map g) := rfl

end OAI.NumberTheory.Langlands.RawPP
