module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
import OAI.NumberTheory.Langlands.Quiet

/-!
# Powering a socket

The action realizing the cylinder system of any backlit socket gives
a coherent power structure.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Socket

open CategoryTheory.Langlands

open scoped Ac

theorem exists_power [ActionRealization.{0}] {B : Bench} (s : Socket B) (h : s.Backlit) :
    ∃ w : s.eye.Power, w.T.Coherent ∧ ∀ Y {X} (p : Sb (s.eye.eval X)),
      w.cyl Y p = s.port.cyl Y p := by
  have d : s.eye.eval.SubquotDense := by
    intro X
    obtain ⟨Y,i,hi⟩ := h.enclose X
    exact ⟨Y,X,i,aid X,hi, (IsoA.refl X).hom_epic⟩
  obtain ⟨T,m,hc,he,hp⟩ := ActionRealization.exists_action d s.port.ten
  change ∀ Y {X} (p : Sb (s.eye.eval X)), s.port.cyl Y p = _ at hp
  have hs (Y) : (T.right Y).Scales (B.rank Y) := by
    refine ⟨he Y, fun X => ?_, B.rank_nonneg Y⟩
    obtain ⟨Z,i,hi⟩ := h.enclose X
    have a : (len _).sb (s.port.cyl Y i.range) = (len _).sb i.range * s.port.rank Y :=
      s.port.sz ..
    rw [hp, Length.sb_push_monic _ (m.move _ _).hom_monic,
      (he Y).sub_range, ← Length.rk, ← Length.rk,
      Length.rk_monic _ ((he Y).map_monic hi), Length.rk_monic _ hi] at a
    rw [a,s.fit.rank,mul_comm]

  refine ⟨⟨T,hs,m,?_⟩, hc, fun Y X p => (hp Y p).symm⟩
  -- As in Gadget.mul_wr: cylinders of graphs.
  intro X Y f Z
  rw [← s.fit.wr]
  let F := s.eye.eval
  let r := T.right Z
  let t : AT (F.seq r) ((tRight Z).seq F) :=
    ⟨fun X => (m.move X Z).hom, fun g => m.natural g _⟩
  have a : (F.seq r).graphSb (r.map f) = r.sub (F.graphSb f) := by
    rw [AF.graphSb_eq_range, AF.graphSb_eq_range,
      (he Z).sub_range, AF.map_add, AF.map_seq]
    rfl
  refine t.natural_of_graph (f := r.map f) ?_
  rw [a]
  refine le_of_eq ((hp Z (F.graphSb f)).symm.trans ?_)
  exact s.port.ten.cyl_graph ..

end OAI.NumberTheory.Langlands.LatticeModifications.Socket
