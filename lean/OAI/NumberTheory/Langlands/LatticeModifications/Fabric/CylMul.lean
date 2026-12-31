module

public import OAI.NumberTheory.Langlands.LatticeModifications.Book.BookImage
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Whiskering an ideal multiplication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fabric

open scoped Ac


variable {K : Ac.{0}} [Tensor K] (S : WireSys K)
  {X : K}

private theorem swap_cyl (A B C : K) (p : S.pred X) :
    S.map (tInterchange X A B C).hom (S.ten.cyl _ (S.ten.cyl _ p)) =
      S.ten.cyl _ (S.ten.cyl _ p) := by
  let i := ((tAssoc A B C).symm.trans <|
    ((tBraid ..).tensor (.refl C)).trans (tAssoc ..))
  change S.map ((tAssoc ..).hom ≫ₐ X ◁ₐ i.hom ≫ₐ (tAssoc ..).inv) _ = _
  rw [S.map_seq, S.ten.cyl_assoc, S.map_seq, S.ten.cyl_iso, ← S.ten.cyl_assoc,
    ← S.map_seq, IsoA.hom_inv, S.map_aid]

variable {S} {α : Type} {b : Book K α} {A B C : Finset α}

theorem whisker_mul (r : Book K α)
    {p : S.pred (b.v A)} {q : S.pred (b.v C)}
    (h : S.map (b.mul A B C) (S.ten.cyl _ p) ≤ q) :
    S.map ((b.tensor r).mul A B C) (S.ten.cyl _ (S.ten.cyl _ p)) ≤
      S.ten.cyl _ q := by
  simp only [Book.tensor]
  rw [S.map_seq, swap_cyl, ← wr_seq_wl, S.map_seq, ← S.ten.cyl_map]
  exact (S.ten.cyl_nat _ _).trans (S.ten.cyl_mono _ h)

end OAI.NumberTheory.Langlands.LatticeModifications.Fabric
