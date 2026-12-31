module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Legacy.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test

/-!
# Legacy embedding on packet categories
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open _root_.CategoryTheory PIT Cube


namespace Legacy.Link

variable {I : Type} {B : Machine I} {D D' : Type} [AddCommGroup D] [AddCommGroup D']
  {R : Turret} {l : Legacy R B D D'}
  {ι ι' : Type} {e : Edict B D ι} {E : Edict (R.machine B) D' ι'}
  (h : l.Link e E)

def arr (p q : e.Packet) :
    (p ⟶ q) →ₗ[ℚ] (h.packet p ⟶ h.packet q) :=
  (E.program.arrow _ _).comp (l.act.comp e.program.rep)

theorem arr_arrow {p q : e.Packet} {x} (a : e.program.Go false p.val q.val x) :
    h.arr _ _ (e.program.arrow p q x) = E.program.arrow _ _ (l.act x) := by
  change E.program.arrow (h.packet p) (h.packet q) (l.act (e.program.rep _)) = _
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact E.program.arrow_zero _ _ (h.go (e.program.go_rep_arrow_sub p q a) q.ok)

@[instance_reducible] def inc : e.Packet ⥤ E.Packet where
  obj := h.packet
  map := h.arr _ _
  map_id p := h.arr_arrow (.id _)
  map_comp {p q r} f g := by
    have a := e.program.go_rep f
    have b := e.program.go_rep g
    rw [e.program.comp_eq, h.arr_arrow (.seq q.ok a b)]
    exact (E.program.arrow_comp (p:=h.packet p) (q:=h.packet q)
      (r:=h.packet r) (h.go a q.ok) (h.go b r.ok)).symm

instance : h.inc.Additive where
  map_add := map_add (h.arr _ _) _ _

theorem cube_inc {n : ℕ} {X : Board B D n} (r : e.program.Runs X) :
    r.cube ⋙ h.inc = (h.runs r).cube := by
  refine CategoryTheory.Functor.ext (by intro; rfl) ?_
  intro x y i
  change _ = 𝟙 _ ≫ (h.runs r).cube.map i ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]
  exact h.arr_arrow (r.go _)

@[instance_reducible] def morphism : e.program.test.Morphism E.program.test where
  f := h.inc
  add := inferInstanceAs h.inc.Additive
  preserves X x := by
    obtain ⟨n,X,r,t,rfl⟩ := x
    rw [map_tot, h.cube_inc]
    exact (h.tile t).rel (h.runs r)

theorem map_arrow {p q : e.Packet} {x} (a : e.program.Go false p.val q.val x) :
    h.inc.map (e.program.arrow p q x) = E.program.arrow _ _ (l.act x) :=
  h.arr_arrow a

theorem rank_packet (p : e.Packet) :
    E.program.test.rank (h.packet p) = e.program.test.rank p :=
  h.rank p.val.box

end Legacy.Link
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
