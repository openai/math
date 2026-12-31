module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Shovel
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Foiled

/-!
# Twinkles through a width
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


private def twist (a b c : Batch M.N) :
    Rib ((a.mul b).mul c) ((a.mul c).mul b) := fun _ => {
  reindex := {
    toFun := fun ((i,j),k) => ((i,k),j)
    invFun := fun ((i,k),j) => ((i,j),k)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  degree := fun _ => add_right_comm _ _ _
  iso := fun _ => (tAssoc _ _ _).trans <|
    ((IsoA.refl _).tensor (tBraid _ _)).trans (tAssoc _ _ _).symm }

variable {z : Stamp M} {y : Turn s l} {p : Sheet M.N Idle}

theorem shimmer (b : Bare s l) (f : z.Final s)
    (h : BroadL M s (mixed I) p) (o : y.Opens p) (e) :
    Twinkle s (spot l (y.width + p.tag.width l.col)) z.mark
      (marked z y.Y e * p).box := by
  have endP := f.2 _ h.allowed h.usage.spare
  have endY := f.2 _ y.usage.toAllowed y.usage.spare
  have inside : y.Opens (z.sheet _ * p) := by
    constructor
    · have u := (Meter.ofMarked (f.1.marked (D := Idle))).clean.use_mul h.clean
      change ∀ᶠ i in s.U.f, (z.sheet _ * p).box.use i ⊆ z.batch.use i ∪ p.box.use i at u
      rw [Stamp.use] at u
      filter_upwards [u, endY.disjoint, o.disjoint] with i he d d'
      exact (Finset.disjoint_union_right.mpr ⟨d,d'⟩).mono_right he
    · change 0 < y.width + ((0 + p.tag.width) l.col : ℝ)
      rw [zero_add]
      exact o.positive
  have g := splash b (h.meter_stamp f.1 endP) inside endY
  change Twinkle s (spot l (y.width + ((0 + p.tag.width) l.col : ℝ))) _ _ at g
  rw [zero_add] at g
  exact g.rib (twist _ _ _)

variable {D : I → Tokens}

theorem pair (b : Bare s l) (f : z.Final s)
    (h : BroadL M s (mixed I) p) (o : y.Opens p) (e)
    (u : Usage s.U s.K s.F (mixed I) D)
    (w : HasWidth s.U s.F D 0)
    (yd : ∀ᶠ i in s.U.f, Disjoint (y.Y i) (D i))
    (pd : ∀ᶠ i in s.U.f, Disjoint (p.box.use i) (D i)) :
    Shares s (marked z y.Y e * p).box
      ((peg D 0).sheet M * (marked z y.Y e * p)).box := by
  have a : (peg D 0).OK s (mixed I) :=
    ⟨⟨w,.of_forall fun _ => rfl⟩,u⟩
  have g := (Broad.ofParcel (a.packParcel (M := M))).relax
  have hu : ((peg D 0).sheet M).box.use = D := use_text ..
  have i := h.mul g (by simpa [Fresh,hu])
  have t : (p * (peg D 0).sheet M).tag.width = p.tag.width := add_zero _
  have oi : y.Opens (p * (peg D 0).sheet M) := by
    constructor
    · have e := h.clean.use_mul g.clean
      rw [hu] at e
      filter_upwards [e,yd,o.disjoint] with j l d c
      exact (Finset.disjoint_union_right.mpr ⟨c,d⟩).mono_right l
    · rw [t]
      exact o.positive
  have x := shimmer b f i oi e
  rw [t] at x
  exact ⟨_,_,shimmer b f h o e,
    (x.rib (Rib.assoc _ _ _)).rib (Rib.braid _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
