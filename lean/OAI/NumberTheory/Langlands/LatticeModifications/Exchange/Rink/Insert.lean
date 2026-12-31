module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Gate battery insertion

Compare on literal outputs using `Atom.move`.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {y : Hall S}
  {U V B : S} {Z : y.cat.ac}

def visit (f : Mor U (B ⊗ₒ V)) (hB : len S B = 1) : Mor (y.w U) (y.w V) :=
  y.w.map f ≫ₐ (y.insert B V hB).hom

theorem before_output (l : y.ix) (f : Mor U V) (a : Mor (y.w V) Z) :
    y.real.map (y.wire l ◁ₐ f) ≫ₐ (y.atom l).output a =
      (y.atom l).output (y.w.map f ≫ₐ a) := by
  have e : y.real.map (y.wire l ◁ₐ f) ≫ₐ ((y.atom l).run V).hom =
      ((y.atom l).run U).hom ≫ₐ (y.view l).map (y.w.map f) :=
    (y.atom l).compare.natural f
  unfold Atom.output
  rw [← Mor.seq_assoc, e, Mor.seq_assoc, AF.map_seq]

theorem after_output (l : y.ix) (a : Mor (y.w U) Z) {T : y.cat.ac} (f : Mor Z T) :
    (y.atom l).output a ≫ₐ (y.view l).map f = (y.atom l).output (a ≫ₐ f) := by
  rw [Atom.output, Atom.output, AF.map_seq, Mor.seq_assoc]

theorem encloses_image {b : Booth y} {c : Cut b} {T : y.cat.ac} {j : Mor T (y.w U)}
    (e : encloses c U j) (l : b.Label) (a : Mor (y.w U) Z) :
    ((b.screen.view l).map (j ≫ₐ a)).range =
      ((y.atom (b.idx l)).output a).push (y.real.sub (c.pad l U)) := by
  rw [← e.2 l, ← Mor.seq_push, Atom.output, ← Mor.seq_assoc, IsoA.inv_hom,
    Mor.aid_seq, AF.map_seq, Mor.range_seq]

private theorem output_visit (l : y.ix) (a : Mor (y.w V) Z)
    (f : Mor U (B ⊗ₒ V)) (hB : len S B = 1) :
    (y.atom l).output (visit f hB ≫ₐ a) =
      y.real.map (y.wire l ◁ₐ f) ≫ₐ ((y.atom l).move B V hB).hom ≫ₐ
        (y.atom l).output a := by
  rw [visit, Mor.seq_assoc, ← before_output]
  unfold Atom.move
  simp [Atom.output]

omit [Measured S] in
theorem pad_preserved (X : S) (f : Mor U V) (c : Sb X) :
    (X ◁ₐ f).push ((tRight U).sub c) ≤ (tRight V).sub c := by
  let t : AT (tRight U) (tRight V) :=
    ⟨fun W => W ◁ₐ f, fun g => (wr_seq_wl g f).trans (wl_seq_wr g f).symm⟩
  exact Mor.sends_iff_push.mp (t.sends_sub c)

/-- Reading the stronger record, followed by a gate, lands within the
weaker cut. -/
theorem visit_image [TensorMeasured S] (h : y.Good)
    {b : Booth y} {c c' : Cut b} {T : y.cat.ac} {j : Mor T (y.w U)}
    (e : encloses c U j) (l : b.Label) (a : Mor (y.w V) Z)
    (f : Mor U (B ⊗ₒ V)) (hB : len S B = 1)
    (le : c l ≤ c' l) :
    ((b.screen.view l).map (j ≫ₐ visit f hB ≫ₐ a)).range ≤
      ((y.atom (b.idx l)).output a).push (y.real.sub (c'.pad l V)) := by
  rw [encloses_image e, output_visit, Mor.seq_push, Mor.seq_push]
  apply Mor.push_mono
  rw [← (h.atom _).insert B V hB (c'.pad l V)]
  apply Mor.push_mono
  rw [← h.scale.exact.sub_push]
  apply AF.sub_mono
  unfold Cut.pad
  rw [amp_eq, cross_sub_l]
  exact (pad_preserved _ f _).trans (AF.sub_mono _ le)

theorem visit_kernel (h : y.Good) (l : y.ix) (a : Mor (y.w V) Z)
    (K : Sb (y.wire l ⊗ₒ V))
    (ha : ((y.atom l).output a).ker = y.real.sub K)
    (f : Mor U (B ⊗ₒ V)) (hB : len S B = 1) :
    rk ((y.view l).map (visit f hB ≫ₐ a)).ker =
      rk ((y.wire l ◁ₐ f).pull (amp B K)) := by
  let r := (y.atom l).run U
  have eq : rk ((y.atom l).output (visit f hB ≫ₐ a)).ker =
      rk ((y.view l).map (visit f hB ≫ₐ a)).ker := by
    rw [Atom.output, Mor.ker_seq, r.pull_eq_push]
    exact (len _).sb_push_monic r.inv_monic _
  rw [← eq, output_visit, Mor.ker_seq, Mor.ker_seq, ha,
    ← (h.atom l).insert B V hB K, (IsoA.hom_monic _).pull_push, ← h.scale.exact.sub_pull]
  exact h.scale.sb_eq _

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
