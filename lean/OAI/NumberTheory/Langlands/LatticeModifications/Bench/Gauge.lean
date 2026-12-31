module

public import OAI.NumberTheory.Langlands.LatticeModifications.ResizeSpray
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Inner action in a tiny region

Similar to `Stored.MatchMove`; here we need support control and right whisker.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench

open CategoryTheory.Langlands

open scoped Ac

variable (B : Bench) (u : IsoA (B.F (tUnit B.N)) (B.F (tUnit B.N)))

private theorem cancel {X Y Z : B.J} (e : IsoA X Y) {f g : Mor Y Z}
    (h : e.hom ≫ₐ f = e.hom ≫ₐ g) : f = g :=
  (e.hom_seq_eq_iff.mp h).trans (e.inv_hom_seq g)

private def scalar (X : B.N) : IsoA (B.F X) (B.F X) :=
  (B.F.iso (tLUnit X)).symm.trans
    ((B.A.wrIso u X).trans (B.F.iso (tLUnit X)))

private theorem scalar_left (X : B.N) :
    B.A.wr u.hom X ≫ₐ B.F.map (tLUnit X).hom =
      B.F.map (tLUnit X).hom ≫ₐ (scalar B u X).hom :=
  ((B.F.iso (tLUnit X)).hom_seq_eq_iff.mpr rfl).symm

private theorem scalar_right (X : B.N) :
    B.A.wl X u.hom ≫ₐ B.F.map (tRUnit X).hom =
      B.F.map (tRUnit X).hom ≫ₐ (scalar B u X).hom := by
  rw [← tBraid_tLUnit, AF.map_seq, ← Mor.seq_assoc, B.A.wl_braid,
      Mor.seq_assoc, scalar_left, Mor.seq_assoc]

private theorem scalar_wr (X Y : B.N) :
    B.A.wr (scalar B u X).hom Y = (scalar B u (X ⊗ₒ Y)).hom := by
  refine cancel B (B.A.wrIso (B.F.iso (tLUnit X)) Y) ?_
  rw [Active.wrIso_hom, AF.iso_hom, ← Active.wr_seq, ← scalar_left,
      Active.wr_seq, Active.wr_passive, ← tAssoc_tLUnit, AF.map_seq, ← Mor.seq_assoc,
      Active.wr_assoc, Mor.seq_assoc, scalar_left, Mor.seq_assoc]

private theorem implements {X Y : B.N} (f g : B.Arr X Y)
    (h : B.A.wr f (tUnit B.N) ≫ₐ B.A.wl Y u.hom =
      B.A.wl X u.hom ≫ₐ B.A.wr g (tUnit B.N)) :
    f ≫ₐ (scalar B u Y).hom = (scalar B u X).hom ≫ₐ g := by
  refine cancel B (B.F.iso (tRUnit X)) ?_
  rw [AF.iso_hom, ← Mor.seq_assoc, ← Active.wr_unit, Mor.seq_assoc, ← scalar_right,
      ← Mor.seq_assoc, h, Mor.seq_assoc, Active.wr_unit, ← Mor.seq_assoc, scalar_right, Mor.seq_assoc]

theorem gauges (ν : B.S.Move) : B.Gauges ν := by
  intro d hd
  obtain ⟨k,_,_,_,a,b⟩ := B.S.extend ν hd
  obtain ⟨u,s,h⟩ := B.s.inner (hd.sup (hd.act ν)) b
  refine ⟨⟨scalar B u, fun X => ?_, fun X Y Z f t => ?_⟩⟩
  · exact (B.s.supports_passive _ (tLUnit X).inv).seq
      ((s.wr X).seq (B.s.supports_passive _ (tLUnit X).hom))
  · rw [← t a, scalar_wr]
    exact implements B u f _ (h f)

end OAI.NumberTheory.Langlands.LatticeModifications.Bench
