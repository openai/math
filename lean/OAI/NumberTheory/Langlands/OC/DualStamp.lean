module

public import OAI.NumberTheory.Langlands.OC.Stamp
public import OAI.NumberTheory.Langlands.OCDual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalWindow

/-!
Compatibility of window matrix actions with reversal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections

section

variable {R S : Arith} {v : R.Place} {w : S.Place}
    {a b c d : ℝ} {A B : R.Bundle} {A' B' : S.Bundle}
    {f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)}
    {x : Mor A.gen B.gen} (p : Stamp v a b A B f x)

lemma Stamp.mapOf (g : Mor A.obj B.obj) :
    Stamp v a b A B ((v.reduce a b).map g) (A.map B g) :=
  ⟨v.printable_map A B g, (v.print_map ..).symm⟩

include p

lemma Stamp.cat {C : R.Bundle} {g y} (q : Stamp v a b B C g y) :
    Stamp v a b A C (f ≫ₐ g) (x ≫ₐ y) := by
  refine ⟨p.clear.seq q.clear, ?_⟩
  rw [Arith.Place.print_seq _ _ p.clear q.clear, p.eq_print, q.eq_print]

lemma Stamp.square_pre (C : R.Bundle) {i : Mor C.obj A.obj}
    {j : Mor C.obj B.obj} (s : C.map A i ≫ₐ x = C.map B j) :
    (v.reduce a b).map i ≫ₐ f = (v.reduce a b).map j := by
  have e := (Stamp.mapOf i).cat p
  rw [s] at e
  rw [e.eq_print, Arith.Place.print_map]

variable {r : Arith.Reversal R S} (h : r.Reflects v w)
    (had : a + d = 0) (hbc : b + c = 0)

lemma Stamp.reflect {g}
    (q : Stamp w c d (r.bundle B) (r.bundle A) g (r.g.map x)) :
    g ≫ₐ (h.reduceIso had hbc A).hom =
      (h.reduceIso had hbc B).hom ≫ₐ r.tmap f := by
  obtain ⟨C, i, j, -, hi, eq⟩ := p.clear.present
  have pre : (w.reduce c d).map (r.map B C i) ≫ₐ g = (w.reduce c d).map (r.map A C j) := by
    apply q.square_pre (r.bundle C)
    rw [r.map_map, r.map_map, ← r.g.map_seq, eq]
  have cancel : ((w.reduce c d).map (r.map B C i)).IsIso := by
    refine Mor.IsIso.of_seq_left ?_ (h.reduceIso had hbc B).hom_isIso
    rw [h.reduceIso_nat]
    exact (h.reduceIso had hbc C).hom_isIso.seq (r.tmap_isIso (hi a b))
  apply cancel.cancel_left.mp
  rw [← Mor.seq_assoc, pre, h.reduceIso_nat,
    ← Mor.seq_assoc _ (h.reduceIso had hbc B).hom, h.reduceIso_nat,
    Mor.seq_assoc, ← r.tmap_seq, p.square C eq]

def Data.Mirror.window (m : Data.Mirror r A A') :
    IsoA (w.reduce c d A'.obj) (r.tor (v.reduce a b A.obj)) :=
  ((w.reduce c d).iso m.fits.lift).trans (h.reduceIso had hbc A)

lemma Stamp.rev (m : Data.Mirror r A A') (n : Data.Mirror r B B') {g}
    (q : Stamp w c d B' A' g (r.g.send n.iso m.iso x)) :
    g ≫ₐ (m.window h had hbc).hom =
      (n.window h had hbc).hom ≫ₐ r.tmap f := by
  let i := (w.reduce c d).iso m.fits.lift
  let j := (w.reduce c d).iso n.fits.lift
  have post : Stamp w c d A' (r.bundle A) i.hom m.iso.hom := by
    rw [← m.fits.map_lift_hom]; exact Stamp.mapOf _
  have pre : Stamp w c d (r.bundle B) B' j.inv n.iso.inv := by
    rw [← n.fits.map_lift_inv]; exact Stamp.mapOf _
  have e := pre.cat (q.cat post)
  rw [Contra.send, Mor.seq_assoc, IsoA.inv_hom_seq, Mor.seq_assoc,
    IsoA.inv_hom, Mor.seq_aid] at e
  have s := p.reflect h had hbc e
  change g ≫ₐ i.hom ≫ₐ _ = (j.hom ≫ₐ _) ≫ₐ _
  apply j.inv_isIso.cancel_left.mp
  simpa only [Mor.seq_assoc, IsoA.inv_hom_seq] using s

end

namespace Realization

variable {s : Scale} {B E : Base} {r : Arith.Reversal B.R E.R}
    (ρ : Realization s B) (h : B.Dual E r)
    {a b c d : ℝ} (had : a + d = 0) (hbc : b + c = 0)
    {F : LField} (v : Place F) (X Y : Wire s)

/-- Window reversal at a wire: via the packing mirror and standard window reversal. -/
abbrev dualWindow :
    IsoA ((E.place F v).reduce c d ((ρ.dual h).obj X).obj)
      (r.tor ((B.place F v).reduce a b (ρ.obj X).obj)) :=
  (ρ.mirror r X).window (h.place F v) had hbc

/-- On the transferred realization, local window actions are given by
the reversal on torsion of source-side actions of the transposes. -/
theorem win_dual [PathAPI] [WinAPI] [AdeleBoxBound]
    (g : X.space.grade = Y.space.grade)
    {M : Mat X.space Y.space v.Comp} (hm : M.AtMost 0) :
    (ρ.dual h).win v c d X Y M ≫ₐ (ρ.dualWindow h had hbc v Y).hom =
      (ρ.dualWindow h had hbc v X).hom ≫ₐ r.tmap (ρ.win v a b Y X M.transpose) := by
  obtain ⟨N, hn, e⟩ := Mat.fine_approx g hm (min (-Arith.width a b) (-Arith.width c d))
  have p := ρ.stamp (a := a) (b := b) Y X hm.transpose hn.transpose
    (e.transpose.mono (min_le_left ..))
  exact p.rev _ _ _ _ _ ((ρ.dual h).stamp X Y hm hn (e.mono (min_le_right ..)))

end Realization

end OAI.NumberTheory.Langlands.OC
