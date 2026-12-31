module

public import OAI.NumberTheory.Langlands.OC.PrismDuo
public import OAI.NumberTheory.Langlands.OC.Prism.PrismStrong
public import OAI.NumberTheory.Langlands.OC.Prism.PrismScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PrintCyl
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
Explicit comparisons on window arrows related by the prism.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {R S : Arith} {v : R.Place} {a b a' b' : ℝ} {A B : R.Bundle}

namespace Stamp

theorem natural (m : Arith.AddMap R S) {w : S.Place}
    (e : AI ((v.reduce a b).seq m.c) (m.c.seq (w.reduce a' b')))
    {f g x} (h : Stamp v a b A B f x)
    (k : Stamp w a' b' (m.bundle A) (m.bundle B) g (m.g.map x)) :
    g ≫ₐ (e.app B.obj).inv = (e.app A.obj).inv ≫ₐ m.c.map f := by
  obtain ⟨C,i,j,_,hi,hs⟩ := h.clear.present
  have s : m.g.map x ≫ₐ (m.bundle B).map (m.bundle C) (m.c.map i) =
      (m.bundle A).map (m.bundle C) (m.c.map j) := by
    rw [m.bundle_map, m.bundle_map, ← m.g.map_seq, hs]
  have nat {X : R.C} (z : Mor X C.obj) :
      (e.app X).inv ≫ₐ m.c.map ((v.reduce a b).map z) =
        (w.reduce a' b').map (m.c.map z) ≫ₐ (e.app C.obj).inv :=
    (e.inv_natural z).symm
  rw [← (m.c.map_isIso (hi a b)).monic.cancel, Mor.seq_assoc, Mor.seq_assoc,
    ← m.c.map_seq, h.square _ hs, nat, nat, ← Mor.seq_assoc, k.square _ s]

theorem lft (T : R.Bundle) {f x} (h : Stamp v a b A B f x) :
    Stamp v a b (A.tensor T) (B.tensor T) (v.lftMap A T B f) (x ▷ₐ T.gen) :=
  ⟨h.clear.tensor (v.printable_aid T), by
    rw [h.eq_print]
    exact (Arith.Place.print_lft a b A T B h.clear).symm⟩

theorem reset {f x} (s : Stamp v a b A B f x) {i j} (h : i = A.iso) (k : j = B.iso) :
    Stamp v a b {A with iso := i} {B with iso := j} f x := by
  subst i j
  exact s

end Stamp

namespace Prism.Duo

variable {n m : ℕ}

theorem strong {F : Arith.Map R S} {k : F.Strong} {w : S.Place}
    {f g} (h : (Prism.strong F k).Duo v w a b a b n m A B f g)
    (e : F.place v = w) :
    g ≫ₐ (F.reduceIso e a b B.obj).inv =
    (F.reduceIso e a b A.obj).inv ≫ₐ F.c.map f := by
  obtain ⟨_,s,t⟩ := h.witness
  exact s.natural F.toAddMap (F.reduceAI e a b) t

/-- For rescaling, identify the charges along the grade equality.
After this identification the comparison uses tensoring by
the ribbon object. -/
theorem rescale {c : {x : ℝ // 0 < x}} {I : Ribbon R.B} {k : I.Valid}
    {w : (R.scale c).Place} {f g}
    (h : (Prism.rescale c k).Duo v w a b a' b' n m A B f g)
    (e : v.Scales w c) (ha : c.val * a = a') (hb : c.val * b = b') :
    let T (l : ℕ) := I.bun (charge c l)
    let g' := Eq.rec (motive := fun l _ =>
      Mor (w.reduce a' b' (A.tensor (T n)).obj) (w.reduce a' b' (B.tensor (T l)).obj))
      g h.grade.symm
    g' ≫ₐ (e.reduceIso ha hb (B.tensor (T n)).obj).inv =
    (e.reduceIso ha hb (A.tensor (T n)).obj).inv ≫ₐ v.lftMap A (T n) B f := by
  have := h.grade
  subst m
  intro T g'
  obtain ⟨x,s,t⟩ := h.witness
  apply (s.lft (T n)).natural (R.scaleMap c).toAddMap (e.reshape.reduceAI ha hb)
  have r : (Prism.rescale c k).map n n A B x = x ▷ₐ (T n).gen := by
    change I.genericRibbon.holdMap x _ _ = _
    rw [Ribbon.holdMap, Ribbon.change_self]
    rfl
  rw [r] at t
  exact t.reset (R.scaleMap_iso c (A.tensor (T n))) (R.scaleMap_iso c (B.tensor (T n)))

end Prism.Duo
end OAI.NumberTheory.Langlands.OC
