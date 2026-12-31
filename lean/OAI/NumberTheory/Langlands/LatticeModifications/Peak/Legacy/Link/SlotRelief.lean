module

public import OAI.NumberTheory.Langlands.LatticeModifications.Front
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Line
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Breeze

/-!
# Legacy slots carry relief
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open _root_.CategoryTheory DG PIT

namespace Legacy.Link
open Edict

variable {I : Type} {B : Machine I} {D D' : Type} [AddCommGroup D] [AddCommGroup D']
  {R : Turret} {l : Legacy R B D D'}
  {ι ι' : Type} {e : Edict B D ι} {E : Edict (R.machine B) D' ι'}
  {h : l.Link e E} {w : E.Packet}

namespace Fits

variable (s : h.Fits w) {p q : e.Packet}

/-- Lines transport through prepend. -/
theorem line {f : p ⟶ q} {x} (a : Line f x) :
    Line (s.act.map f) ((l.act x).wl w.val.box) where
  go := Program.Go.wl (h.packet p).ok (h.packet q).ok w.ok (h.go a.go q.ok)
  arrow := by rw [a.arrow,s.arrow a.go]; rfl

private theorem white {p q} {x : MX B p q} (z : WhiteMX x) :
    WhiteMX ((l.act x).wl w.val.box) := by
  obtain ⟨rfl,t⟩ := z
  rw [eq_of_heq t]
  exact ⟨rfl,heq_of_eq (MX.wl_id ..)⟩

theorem track {f : p ⟶ q} (a : Track f) :
    Track (s.act.map f) := by
  obtain ⟨x,b,z⟩ := a
  exact ⟨_,s.line b,white z⟩

private theorem obj_lean (d) :
    s.act.obj (e.lean p (-d)) = E.lean (s.act.obj p) (-(l.yaw d)) := by
  refine packet_ext rfl ?_
  change w.val.tag + l.entry (p.val.tag + .pure (-d)) =
    (w.val.tag + l.entry p.val.tag) + .pure (-(l.yaw d))
  have e : l.entry (.pure (-d)) = .pure (-(l.yaw d)) := Entry.ext rfl rfl (map_neg _ _)
  rw [map_add,e,add_assoc]

theorem wind (L : e.Leans) (K : E.Leans) (d : D) :
    L.wind (-d) ⋙ s.act = s.act ⋙ K.wind (-(l.yaw d)) := by
  refine CategoryTheory.Functor.ext (fun _ => s.obj_lean d) ?_
  intro p q f
  have t := Line.rep f
  exact (s.line (t.wind L (-d))).uniq
    (Line.cast _ _ HEq.rfl ((s.line t).wind K (-(l.yaw d))))

private theorem track_cast {f g : e.Packet ⥤ E.Packet} (a : f = g) (p) :
    Track ((eqToIso a).hom.app p) := by
  subst g
  exact Track.cast rfl

/-- The prepend functor carries unary relief onto peak relief. -/
theorem relief (L : e.Bends) (K : E.Bends) {d : D} (hd : e.head.eff d) :
    ∃ i : (e.relief d).move.f ⋙ s.act ≅ s.act ⋙ (E.relief (l.yaw d)).move.f,
      ∀ p, s.act.map ((e.relief d).s.app p) ≫ i.hom.app p =
        (E.relief (l.yaw d)).s.app (s.act.obj p) := by
  rw [L.relief hd,K.relief (h.relief hd)]
  have g := s.wind L.toLeans K.toLeans d
  refine ⟨eqToIso g,fun p => ?_⟩
  exact ((s.track (Track.fly L.toLeans hd p)).comp (track_cast g p)).uniq
    (Track.fly K.toLeans (h.relief hd) (s.act.obj p))

end Fits

private theorem via {A B C D : Type} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] [SmallCategory D] {g : A ⥤ C} {F : C ⥤ D} {m : A ⥤ B} {d : B ⥤ D}
    {t} (e : m.obj = t)
    (i : ∀ p, F.obj (g.obj p) ≅ d.obj (t p))
    (nat : ∀ a b (f : a ⟶ b), ∃ k, HEq (m.map f) k ∧
      F.map (g.map f) ≫ (i b).hom = (i a).hom ≫ d.map k) :
    Nonempty (g ⋙ F ≅ m ⋙ d) := by
  subst t
  refine ⟨NatIso.ofComponents i ?_⟩
  intro a b f
  obtain ⟨k,h,u⟩ := nat a b f
  rw [← eq_of_heq h] at u
  exact u

theorem Over.gen {F} (o : h.Over w F) :
    ∃ s : h.Fits w,
      Nonempty (e.program.test.gen ⋙ F.h ≅ s.act ⋙ E.program.test.gen) := by
  obtain ⟨s,i,u⟩ := o
  refine ⟨s,via (t := h.prepend s) rfl i ?_⟩
  intro p q f
  have t := Line.rep f
  rw [t.arrow]
  exact ⟨_,heq_of_eq (s.arrow t.go),u _ _ _ t.go⟩

end Legacy.Link
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
