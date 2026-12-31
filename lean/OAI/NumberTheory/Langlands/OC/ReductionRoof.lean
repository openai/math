module

public import OAI.NumberTheory.Langlands.OC.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UISimple
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-!
# A roof certifying passage of a window map

A componentwise enlargement away from the place clears the generic
maps of a stamping. The enlarged targets form an integrable family.
Thus when passing reduced bundles/maps, passage of the window map
boils down to that of reductions of two integral maps (one giving
isomorphisms).
-/

@[expose] public section
noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections.Arith

variable {I : Type} {U : UFrame I} {R : I → _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {S : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith}
  {p : Passage U R S}
  (v : ∀ i, (R i).Place) (w : S.Place) (a b : ℝ)
  {A B : ∀ i, (R i).Bundle} {A' B' : S.Bundle}
  (x : Bridge p A A') (y : Bridge p B B')
  (f : ∀ i, Mor ((v i).reduce a b (A i).obj) ((v i).reduce a b (B i).obj))
  (g : Mor (w.reduce a b A'.obj) (w.reduce a b B'.obj))

def ReductionRoof : Prop :=
  ∃ (C : ∀ i, (R i).Bundle) (C' : S.Bundle) (z : Bridge p C C')
    (e : ∀ i, Mor (B i).obj (C i).obj) (j : ∀ i, Mor (A i).obj (C i).obj),
    (∀ i, (((v i).reduce a b).map (e i)).IsIso) ∧
    (∀ i, f i ≫ₐ ((v i).reduce a b).map (e i) = ((v i).reduce a b).map (j i)) ∧
    g ≫ₐ (w.reduce a b).map (y.mor z e) = (w.reduce a b).map (x.mor z j)

variable {v w a b x y f g}

theorem ReductionRoof.of_stamp
    {q : ∀ i, Mor (A i).gen (B i).gen} {r} (hs : ∀ i, Stamp (v i) a b (A i) (B i) (f i) (q i))
    (ht : Stamp w a b A' B' g r) (h : x.GenMor y q r)
    {D : ∀ i, (R i).Twist}
    (k : ∀ i, (D i).Away (v i))
    (u : ∃ c, ∀ᶠ i in U.f, |(D i).deg| ≤ c)
    (t : ∀ i, (A i).Budget (B i) (q i) (D i)) :
    ReductionRoof v w a b x y f g := by
  let C i := (B i).twist (D i)
  have uc : UI U C := by
    let : ∀ i, Coherent (R i) := p.coherent_src
    have dc : UI U (fun i => (D i).form.rep) := by
      obtain ⟨c,hc⟩ := u
      exact UI.of_line c (.of_forall fun _ => ⟨.refl _⟩) hc
    exact (p.closed.tensor y.ui dc).of_iso (.of_forall fun _ => ⟨.refl _⟩)
  let e i : Mor (B i).obj (C i).obj := (B i).grow (k i).nonneg
  let j i : Mor (A i).obj (C i).obj := (t i).lift
  have he i : q i ≫ₐ (B i).map (C i) (e i) = (A i).map (C i) (j i) := by
    unfold C e j
    rw [Bundle.map_grow, Mor.seq_aid, (t i).map_lift]
  let z := p.bridge uc
  refine ⟨C,_,z,e,j,fun i => (k i).iso _ _ _,fun i => (hs i).square _ (he i),?_⟩
  exact ht.square _ (((h.seq (y.GenMor_mor z e)).congr (.of_forall he)).unique
    (x.GenMor_mor z j))

end OAI.NumberTheory.Langlands.OC
