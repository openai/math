module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Transverse
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Profiles

What one test sees: over its unique mark, the inclusion of a specified
subobject in the coefficient heart. Respect transverse pullback.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory Oriel
open scoped Ac

section
variable {C : TriCat.{0}} {X Y Z W : C}

theorem exists_dock (C : TriCat.{0}) {X Y W : C} (f : X ⟶ W) (g : Y ⟶ W) :
    ∃ Z, ∃ h : Z ⟶ W, Dock (C := C) h f g := by
  obtain ⟨_,q,t⟩ := C.cone g
  obtain ⟨_,_,s⟩ := C.fiber (f ≫ q)
  exact ⟨_,_,_,rfl,_,_,t,s⟩

variable {f : X ⟶ W} {g : Y ⟶ W} {h : Z ⟶ W}

theorem map_dock {D : TriCat.{0}} {F : C ⥤ D}
    (m : TriCat.Exact F) (d : Dock (C := C) h f g) :
    Dock (C := D) (F.map h) (F.map f) (F.map g) := by
  obtain ⟨_,rfl,_,_,t,s⟩ := d
  exact ⟨_,F.map_comp ..,_,_,m t,by rw [← F.map_comp]; exact m s⟩

variable {X' Y' Z' W' : C}

private theorem unique_dock {h' : Z' ⟶ W}
    (d : Dock (C := C) h f g) (d' : Dock (C := C) h' f g) :
    Same h h' := by
  obtain ⟨_,rfl,_,_,t,s⟩ := d
  obtain ⟨_,rfl,s'⟩ := d'.withCone t
  obtain ⟨_,e⟩ := s.fiber_iso s'
  exact Same.post ⟨_,e.symm⟩ _

private theorem same_dock {f' : X' ⟶ W'} {g' : Y' ⟶ W'} {h' : Z' ⟶ W'}
    (e : W ≅ W') (u : Same (f ≫ e.hom) f') (v : Same (g ≫ e.hom) g')
    (d : Dock (C := C) h f g) (d' : Dock (C := C) h' f' g') :
    Same (h ≫ e.hom) h' := by
  have r : Same ((h' ≫ e.inv) ≫ e.hom) h' := by simp [Same.refl]
  exact ((unique_dock d (d'.transfer e r u v)).post e.hom).trans r
end

variable {H : Heart} {m : Mint H} {r : ℝ} {V : H.C}
  {W X Y Z : m.metal.C.Obj}
  {e : W ≅ m.up.obj V} {A B : Sb V}
  {f : X ⟶ W} {g : Y ⟶ W}

def Profile (e : W ≅ m.up.obj V) (A : Sb V) (f : X ⟶ W) :=
  Same (f ≫ e.hom) (m.up.map A.incl)

namespace Profile

theorem green (p : Profile e A f) (h : m.Good r) :
    Green m.metal f :=
  Green.transfer e p (green_up h A.incl_monic)

theorem leads (p : Profile e A f) (q : Profile e B g) (l : A ≤ B) :
    Leads f g :=
  Leads.cancel e.hom ((Same.leads p).trans
    ((leads_up m B.incl_monic (by simpa using l)).trans (Same.symm q).leads))

theorem same (p : Profile e A f) (q : Profile e A g) : Same f g :=
  Same.cancel e.hom (Same.trans p (Same.symm q))

theorem meet (p : Profile e A f) (q : Profile e B g) (h : m.Good r)
    (s : A ⊔ B = ⊤) {k : Z ⟶ W}
    (d : Dock (C := m.metal.C.triCat) k f g) :
    Profile e (A ⊓ B) k :=
  same_dock (C := m.metal.C.triCat) e p q d
    (dock_up h (Sb.incl_monic _) A.incl_monic B.incl_monic (by simp) (by simpa using s))

theorem id (e : W ≅ m.up.obj V) : Profile e ⊤ (𝟙 W) := by
  have a : (aid V).Monic := fun _ _ h => by simpa using h
  refine Same.trans ?_ (same_up m a (Sb.incl_monic _) (by simp))
  refine ⟨e,?_⟩
  change 𝟙 _ ≫ _ = _ ≫ m.up.map (𝟙 _)
  rw [m.up.map_id, Category.id_comp, Category.comp_id]

theorem change (p : Profile e A f) (s : Same g f) : Profile e A g :=
  (s.post e.hom).trans p

end Profile
end OAI.NumberTheory.Langlands.LatticeModifications.Stern
