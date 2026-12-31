module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Jet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Graph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Crossing bridges

Across a bridge the images of evaluation correspond. In particular,
this can enable a comparison at split widths, between an evaluation
from the unary arithmetic and the one computed in the product.
Here we include identifications
`l`, `w` of the objects. A comparison description of evaluation transports to
the new site (`sq'`), which shows that via the bridge and these identifications
the evaluations themselves agree (`comp`). Then we can transfer their ranges
(`eval_pull`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Bridge

open scoped Ac ENNReal
open ArithmeticIntersections Arith
variable {R S : Arith} {V T : Ac} [Abel V] [Abel T]
  {D : Drum R.C V} {E : Drum S.C T} (m : AddMap R S) {g : AF V T} (b : D.Bridge E m.c g)
  {ℓ : Length T ℝ≥0∞} {M : ℝ} (d : E.Law ℓ M) (h : g.Exact)
  {L W : R.Bundle} {L' W' : S.Bundle}

theorem sat {p} (hp : W.Rational p) :
    (m.bundle W).sat (m.g.sub p) = m.c.sub (W.sat p) := by
  have u : p = (W.map hp.quotBundle (W.sat p).proj).ker := by
    rw [hp.quotBundle_map]; simp
  rw [u, Bundle.sat_ker, m.exactG.sub_ker, ← m.bundle_map, Bundle.sat_ker]
  exact (m.exactC.sub_ker _).symm

include d h

theorem jet_pull {p p'} (hp : W.Rational p) (hp' : W'.Rational p')
    (w : Mor (m.bundle W).obj W'.obj) (eq : ((m.bundle W).map W' w).pull p' = m.g.sub p) :
    g.sub (D.jet W p) = ((b.high.app W.obj).hom ≫ₐ E.high.map w).pull (E.jet W' p') := by
  rw [Mor.seq_pull, ← d.jet_pull hp', eq, Drum.jet, Drum.jet, sat m hp,
    ← h.rightExact.seq_sub, ← m.exactC.seq_sub, b.high.pull_sub]

theorem eval_pull {e e' a a'} (r : D.Evaluation L W e a) (r' : E.Evaluation L' W' e' a')
    (he : L.Rat W e)
    (l : IsoA (m.bundle L).obj L'.obj) (w : IsoA (m.bundle W).obj W'.obj)
    (eq : (m.bundle L).map L' l.hom ≫ₐ e' = m.g.map e ≫ₐ (m.bundle W).map W' w.hom) :
    g.sub a.range = ((b.high.app W.obj).hom ≫ₐ E.high.map w.hom).pull a'.range := by
  obtain ⟨X, i, j, sq, mon, -⟩ := comparison he
  have sq' : L'.map (m.bundle X) (l.inv ≫ₐ m.c.map i) =
      e' ≫ₐ W'.map (m.bundle X) (w.inv ≫ₐ m.c.map j) := by
    rw [L'.map_seq (m.bundle L), W'.map_seq (m.bundle W), m.bundle_map, m.bundle_map]
    apply ((m.bundle L).mapIso L' l).hom_epic.cancel.mp
    rw [Bundle.mapIso_hom, Bundle.map_seq_map_seq, ← Mor.seq_assoc _ e', eq]
    rw [Mor.seq_assoc, Bundle.map_seq_map_seq]
    simp [sq]
  have comp : g.map a ≫ₐ (b.high.app W.obj).hom ≫ₐ E.high.map w.hom =
      (b.mid.app L.obj).hom ≫ₐ E.mid.map l.hom ≫ₐ a' := by
    apply (d.exact.map_monic (w.inv_monic.seq (m.exactC.map_monic mon))).cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, ← E.high.map_seq, w.hom_inv_seq,
      Mor.seq_assoc, Mor.seq_assoc, r' _ _ _ sq']
    have n {X Y} (k : Mor X Y) := b.high.natural k
    simp only [AF.seq_map] at n
    rw [← n, ← Mor.seq_assoc, ← g.map_seq, r _ _ _ sq, g.map_seq, Mor.seq_assoc,
      n, ← Mor.seq_assoc, b.num, Mor.seq_assoc]
    rw [← Mor.seq_assoc (E.mid.map l.hom), E.num.natural, Mor.seq_assoc,
      ← E.high.map_seq, l.hom_inv_seq]
    rfl
  rw [h.sub_range, ← (show ((b.high.app W.obj).hom ≫ₐ E.high.map w.hom).Monic from
    (b.high.app W.obj).hom_monic.seq (E.high.iso w).hom_monic).pull_push (g.map a).range,
    ← Mor.range_seq, comp, (b.mid.app L.obj).hom_epic.range_seq,
    ← E.mid.iso_hom, (E.mid.iso l).hom_epic.range_seq]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Bridge
