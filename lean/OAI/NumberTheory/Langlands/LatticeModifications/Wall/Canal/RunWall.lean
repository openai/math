module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Translation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Closing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Fly
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleTrip

/-!
# # Exchange behavior on rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {r : S.Rattle}

lemma wall_even {T : Trait S} : (wall r T).Even where
  pass _ _ _ _ _ a y h := by
    change r.Joins (T.input.app (0 : R.Coord _)) a.data y at h
    rw [Trait.input_zero] at h
    exact ⟨⟨y,a.g,fun i => (h.mark_iff ..).mp (a.mark i)⟩,rfl,rfl⟩
  back _ _ _ _ _ c x h := by
    change r.Joins (T.input.app (0 : R.Coord _)) x c.data at h
    rw [Trait.input_zero] at h
    exact ⟨⟨x,c.g,fun i => (h.mark_iff ..).mpr (c.mark i)⟩,rfl⟩
  lands {b x y} h := by
    change r.Joins (T.input.app (0 : R.Coord _)) _ _
    erw [← b.zero,T.input.naturality]
    exact Rattle.Joins.map h b.red

variable [ClearSky R] {A : Ordnance S} {B : Ordnance r.dst}

lemma wall_runs {M : Model (.plain S 1) A.T} {m n} {s : r.Roll A M B m n}
    (f : s.Flies) :
    Runs (wall r A.T).current s.arch := by
  apply translate wall_even
  intro _ u x h
  obtain ⟨y,e,j⟩ := f u x (Eq.symm h)
  exact ⟨y,j,e.symm⟩
lemma wall_narrow (m : r.Match A B) {o : r.Spark A} (z : o.Valid) :
    Narrow (wall r A.T).current B.T := by
  have fc : (wall r A.T).Functional := by
    intro _ _ _ _ _ _ _ _ e e' d
    exact Badge.ext d (Eq.trans e (Eq.symm e'))
  refine Tow.Closing.narrow ?_ fc
  intro b x y z' j j'
  let := b.loc
  obtain ⟨p,rv,haul⟩ := Rattle.Joins.house z m b.t b.nz b.red b.zero j j'
  refine ⟨p,haul.fits,haul.act,?_⟩
  intro c a e
  funext i
  rw [Badge.act_g, ← (rv.map b.red).close_eq, map_one,map_one,inv_one,mul_one]
  exact congrFun e i
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
