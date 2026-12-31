module

public import OAI.NumberTheory.Langlands.Porthole.Core
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.WireSys.Interchange

/-!
# Arrow interchange in independent portholes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u

variable {K C : Ac.{u}} [Tensor K] [Abel C] {F : AF K C} {X X' Y Y' : K}

namespace TensorPP
open bip

variable (T : TensorPP F.pp.toRawPP)

/-- Rectangle as subobject. -/
abbrev rectSb (a : Sb (F X)) (b : Sb (F Y)) : Sb (F (X ⊗ₒ Y)) := T.rect a b

omit [Tensor K] in
private theorem graph_images (f : Mor (F X) (F X')) {r : Sb (F (bip X X'))}
    (hr : r ≤ F.graphSb f) :
    f.push ((F.map fst).push r) = (F.map snd).push r := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (F.mem_graphSb.mp (hr hx)).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, ⟨x,hx,rfl⟩, F.mem_graphSb.mp (hr hx)⟩

theorem wr_push_rect (h : T.Interchange) (f : Mor (F X) (F X'))
    (a : Sb (F X)) (b : Sb (F Y)) :
    (T.active.wr f Y).push (T.rectSb a b) = T.rectSb (f.push a) b := by
  let r := (F.map fst).pull a ⊓ F.graphSb f
  have e : (F.map fst).push r = a := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_,⟨hx,_⟩,rfl⟩
      exact hx
    · intro x hx
      refine ⟨F.pair x (f x), ⟨?_, F.pair_mem_graphSb.mpr rfl⟩, F.fst_pair ..⟩
      simpa using! hx
  have e' {Z} (g : Mor (bip X X') Z) :
      (F.map (g ▷ₐ Y)).push (T.rectSb r b) = T.rectSb ((F.map g).push r) b := h g r b
  have hr : T.rectSb r b ≤ ((tRight Y).seq F).graphSb (T.active.wr f Y) := by
    rw [← T.cyl_graph]
    exact le_trans (T.rect_le_cyl r b) (T.cyl_mono Y inf_le_right)
  rw [← e, graph_images f (show r ≤ F.graphSb f from inf_le_right), ← e', ← e']
  exact graph_images (F := (tRight Y).seq F) (T.active.wr f Y) hr

theorem wl_push_rect (h : T.Interchange) (g : Mor (F Y) (F Y'))
    (a : Sb (F X)) (b : Sb (F Y)) :
    (T.active.wl X g).push (T.rectSb a b) = T.rectSb a (g.push b) := by
  have e : (F.map (tBraid X Y).hom).push (T.rectSb a b) = T.rectSb b a := T.braid_rect a b
  rw [Active.wl, Mor.seq_push, Mor.seq_push, tBraid_inv, e, T.wr_push_rect h]
  exact T.braid_rect _ _

theorem wl_push_cyl_le (h : T.Interchange) (g : Mor (F Y) (F Y')) (a : Sb (F X)) :
    (T.active.wl X g).push (T.cylSb Y a) ≤ T.cylSb Y' a := by
  have e : T.rectSb a (⊤ : Sb (F Y)) = T.cylSb Y a := T.rect_top a
  rw [← e, T.wl_push_rect h]
  exact T.rect_le_cyl _ _

theorem active_commute (h : T.Interchange) (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    T.active.Commute f g := by
  let t : AT ((tRight Y).seq F) ((tRight Y').seq F) :=
    ⟨fun X => T.active.wl X g, fun i => (T.active.wl_natural i g).symm⟩
  apply t.natural_of_graph (f := T.active.wr f Y) (g := T.active.wr f Y')
  rw [← T.cyl_graph, ← T.cyl_graph]
  exact T.wl_push_cyl_le h g _

end TensorPP

variable [Measured C] (p : Porthole F) [p.sys.Independent]

theorem Porthole.interchange : p.ten.Interchange := p.sys.interchange

theorem Porthole.commute (f : Mor (F X) (F X')) (g : Mor (F Y) (F Y')) :
    p.active.Commute f g :=
  p.ten.active_commute p.interchange f g

end OAI.NumberTheory.Langlands
