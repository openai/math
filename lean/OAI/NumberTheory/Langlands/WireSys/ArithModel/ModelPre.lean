module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.PanelModel

/-!
# Pullback in model coordinates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open scoped Ac
open ArithmeticIntersections.Arith.Bundle.Panel

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  (M : S.ArithModel) {X X' Y Y' : C}

noncomputable abbrev prePan (f : Mor X X') (x' : M.Pan X') : M.Pan X :=
  x'.pre (M.mapObj f)

theorem prePan_mul (f : Mor X X') (g : Mor Y Y')
    (z : ((M.bundle X').tensor (M.bundle Y')).Panel) :
    M.prePan (f ⊗ₐ g) (move (M.mulObj X' Y') z) =
      move (M.mulObj X Y) (z.pre (M.mapObj f ⊗ₐ M.mapObj g)) := by
  rw [prePan, move_apply, move_apply, ← pre_seq, ← pre_seq]
  congr 1
  rw [← IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, ← M.mulObj_nat]
  rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

variable [M.R.IsDense] [M.R.FormComplete]

theorem cost_prePan {x' : M.Pan X'} (hx : x'.Bound) (f : Mor X X') (p : S.pred X') :
    (M.prePan f x').cost (M.cut (S.pre f p)) ≤ x'.cost (M.cut p) := by
  rw [cut_pre]
  exact hx.cost_pre (M.mapObj f) _

theorem prePan_cagePan (f : Mor X X') {c : M.R.Curtain} {p : S.pred X} {p' : S.pred X'}
    (hpre : M.prePan f ((c.panel _).widen (M.cut p')) = (c.panel _).widen (M.cut p))
    (hcork : S.mass X - rk p = S.mass X' - rk p')
    {y : M.Pan Y} (hy : c.panel _ ≤ y) :
    M.prePan (f ▷ₐ Y) (M.cagePan p' y) = M.cagePan p y := by
  rw [cagePan, prePan_mul, mapObj_aid, cagePan, pre_cage (M.mapObj f) hpre _ hy]
  rw [← M.mass_bundle, ← M.mass_bundle, show rk (M.cut p) = rk p from M.emb.rk_app p,
    show rk (M.cut p') = rk p' from M.emb.rk_app p', hcork]

end OAI.NumberTheory.Langlands.WireSys.ArithModel
