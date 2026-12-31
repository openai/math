module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Bank

/-!
# Insurance

Cross-wage comparison at one pose-width, possibly different fees on
the two sides. Here we fix two meal credits and compare the shares in
the assembled object for the same mask. The test transfers between stations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

open Stereo

variable [GeneralizedBooleanAlgebra Z]

/-- The share earned by an arbitrary credit. -/
def portion (x : Lot K I) (r : Recipe x.U x.v.lamp Z)
    (Ω : Z) (q : Qty) (S : Mark x) (a : Batch x.M.N) : Sb (r.total Ω q a).obj :=
  Wage.share ⟨r,fun _ _ => True,some fun _ _ => S⟩ Ω q 0 a

theorem portion_cut (w : Wage x.U x.v.lamp Z) (Ω : Z) (q : Qty) (b : ℚ) (a : Batch x.M.N) :
    portion x w.recipe Ω q (w.cut q b) a = w.share Ω q b a := rfl

def Insured (x : Lot K I) (r : Recipe x.U x.v.lamp Z)
    (Ω : Z) (q : Qty) (S T : Mark x) : Prop :=
  ∀ {a w d c}, Ship x q a w d c →
    portion x r Ω q S a ≤ portion x r Ω q T a

variable {t : Twin} {wide : Qty → Prop} {q : Qty}
variable {r : Recipe x.U x.v.lamp Z} {r' : Recipe y.U y.v.lamp Z}
variable (X : Bank x t r wide) (Y : Bank y t r' wide)

open scoped Wage


theorem portion_eq [x.U.CI] (Ω : Z) (S : Mark x) (a : Batch x.M.N) :
    portion x r Ω q S a = spread (r.total Ω q a).β (S a) :=
  Wage.share_eq Ω

include X

theorem Bank.tally_eq (Ω : Z) (h : wide q) (S T : Mark x)
    {a w d c} (v : Ship x q a w d c) :
    tally x r Ω q S T a =
      gap (portion x r Ω q S a) (portion x r Ω q T a) := by
  let := X.ci
  obtain ⟨_,g,_⟩ := X.live
  have as := r.total_assembly X.av (g.earns h v) Ω
  rw [tally, difference_eq as, portion_eq, portion_eq]

variable (Ω : Z) (h : wide q) {S T : Mark x} {S' T' : Mark y}
include h

theorem insured_iff_tracks :
    Insured x r Ω q S T ↔ Tracks x r Ω q S T 0 := by
  constructor
  · intro f a w d c v
    rw [X.tally_eq Ω h _ _ v, mul_zero, gap_eq_zero]
    exact f v
  · intro f a w d c v
    rw [← gap_eq_zero, ← X.tally_eq Ω h _ _ v, f v, mul_zero]

variable {B : Bight x y} (G : Bridge B) (pass : B.Pass wide r r')
include Y G pass

theorem insured_iff
    (s : Steady x t q S) (s' : Steady y t q S') (cs : Compares B q S S')
    (u : Steady x t q T) (u' : Steady y t q T') (cu : Compares B q T T') :
    Insured x r Ω q S T ↔ Insured y r' Ω q S' T' := by
  rw [insured_iff_tracks X Ω h, insured_iff_tracks Y Ω h]
  exact tracks_iff X.toDock Y.toDock G pass Ω h s s' cs u u' cu


omit h X Y G pass

/-- Poses constrain coverage. Always use recipe `r` (so the recipe
field of the wages doesn't matter). -/
def Coverage (x : Lot K I) (r : Recipe x.U x.v.lamp Z)
    (a b : Wage x.U x.v.lamp Z) (R : Z → Qty → ℚ → ℚ → Prop) :=
  ∀ Ω q p p', a.pose q p → b.pose q p' → R Ω q p p' →
    Insured x r Ω q (a.cut q p) (b.cut q p')

variable {a b : Wage x.U x.v.lamp Z} {a' b' : Wage y.U y.v.lamp Z}

include X Y G pass

theorem coverage_iff (R : Z → Qty → ℚ → ℚ → Prop)
    (s : Circulates x t wide a) (s' : Circulates y t wide a') (cs : Tied B a a')
    (u : Circulates x t wide b) (u' : Circulates y t wide b') (cu : Tied B b b') :
    Coverage x r a b R ↔ Coverage y r' a' b' R := by
  have e (Ω q p p') (v : a.pose q p) (w : b.pose q p') :=
    insured_iff X Y Ω (s.wide v) G pass
      (s.steady v) (s'.steady ((cs.pose ..).mp v)) (cs.compares v)
      (u.steady w) (u'.steady ((cu.pose ..).mp w)) (cu.compares w)
  constructor
  · intro f Ω q p p' v' w' h
    have v := (cs.pose ..).mpr v'
    have w := (cu.pose ..).mpr w'
    intro _ _ _ _ t
    exact (e Ω q p p' v w).mp (f Ω q p p' v w h) t
  · exact fun f Ω q p p' v w h => (e Ω q p p' v w).mpr
      (f Ω q p p' ((cs.pose ..).mp v) ((cu.pose ..).mp w) h)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
