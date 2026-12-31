module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Stroke
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Bare

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open DG Filter Bench
variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Folio
variable {ι : Type} (F : Folio M D ι)

namespace Liner
variable {F} [Serre.Available.{0}] {s : F.Setting} {l : F.Liner s}

namespace Bare
variable (n : l.Bare)

abbrev glide (x a p) (hx : F.roll.live x p) :
    IsoA (l.view (F.roll.obj (F.plus x a) p))
         (s.see (l.wire x p hx ⊗ₒ a)) :=
  ((n.iso (F.plus x a) p hx).iso).trans (l.shear x a p hx).symm

lemma glide_shear (x a p) (hx : F.roll.live x p) :
    (n.glide x a p hx).hom ≫ₐ (l.shear x a p hx).hom = l.row (F.plus x a) p hx := by
  change (l.row _ _ _ ≫ₐ (l.shear x a p hx).inv) ≫ₐ _ = _
  rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

lemma glide_load [Rollout.Tools] (o : F.hedge.Open)
    (x : F.seeds.Obj) (a d : F.thread) (f : Thread.Arr a d)
    (hf : Thread.Supported F.hedge.region f) (p) (hx : F.roll.live x p) :
    l.view.map (F.roll.stroke (o.load x a d f hf) p) ≫ₐ (n.glide x d p hx).hom =
      (n.glide x a p hx).hom ≫ₐ s.arr (Thread.left (l.wire x p hx) f) := by
  apply (l.shear x d p hx).hom_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, l.read_load o x a d f hf p hx,
    glide_shear, ← Mor.seq_assoc (n.glide ..).hom, glide_shear]
  exact n.stroke (o.load x a d f hf) p hx hx

end Bare
end Liner
end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
