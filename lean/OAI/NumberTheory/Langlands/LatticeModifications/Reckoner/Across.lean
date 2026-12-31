module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reckoner.Flotation
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open Combinatorics.Langlands

open Filter
open scoped Ac

set_option autoImplicit false

variable {I : Type} [GenericKit.{0}] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {X : I → Type}

variable (U : UFrame I) (c : Capsule (fun _ => C) X)

def Calibrates (all : ℕ → ∀ i, X i → Prop) (P : Helm c) : Prop :=
  ∀ n ε, 0 < ε → ∀ᶠ i in U.f, ∀ x, all n i x →
    ∀ w h d, 0 < h → h ≤ w → P.long i d h →
      gap (P.offer i x d w h) (buoy c i (c.cut i x) w h) ≤ ε * c.mass i * h ∧
      gap (buoy c i (c.cut i x) w h) (P.offer i x d w h) ≤ ε * c.mass i * h

/-- Criteria that some desired stricter anchors have the reach of the haven anchors.
Here haven't asked that all poses in a strict anchor belong to some tier; in particular
we'll seek our high water mark for the strict anchors intersected with the allowed tiers.
So for a reading that doesn't explicitly intersect that way, tier containment should be
ascertained separately. -/
def Reaches (all haven : ℕ → ∀ i, X i → Prop)
    {Region : Type} (anchor : Region → ∀ i, X i → Prop) : Prop :=
  ∀ n, ∃ m R, ∀ᶠ i in U.f, ∀ x, haven n i x →
    ∃ y, all m i y ∧ anchor R i y ∧ c.cut i x = c.cut i y

variable {U c} {all haven : ℕ → ∀ i, X i → Prop}

theorem reaches_self (sub : ∀ n i x, haven n i x → all n i x) :
    Reaches U c all haven haven := fun n =>
  ⟨n,n,Eventually.of_forall fun _ x h => ⟨x,sub _ _ _ h,h,rfl⟩⟩

/-- Transfer to calibrated offers and cofinal anchors. -/
theorem across {P : Helm c}
    {Region : Type} {anchor : Region → ∀ i, X i → Prop}
    {k : ∀ i, Sb (gen C (c.bundle i))}
    (hw : HighWater U c (beacon c) k all haven)
    (cal : Calibrates U c all P)
    (ref : Reaches U c all haven anchor) :
    HighWater U c P k all anchor where
  covers n B ε p := by
    obtain ⟨δ,pos,err⟩ := each_wake B _ (half_pos p)
    filter_upwards [hw.covers n B _ (half_pos p), cal n δ pos] with i t a N x hx m w h d hp ha o
    have s : gap (P.flood x d w h) ((beacon c).flood x () w h) ≤ ε/2 * c.unit i * h := by
      refine (gap_sup ..).trans ((Finset.sum_le_sum ?_).trans (err _ _ _ _ (c.unit_pos i) hp m))
      exact fun j _ => (a _ (hx j) _ _ _ hp ha o).1
    exact (gap_triangle ..).trans ((add_le_add s (t _ _ hx m _ _ () hp ha trivial)).trans
      (by rw [← add_mul, ← add_mul, add_halves]))
  recovers ε p := by
    obtain ⟨_,r,B,t⟩ := hw.recovers _ (half_pos p)
    obtain ⟨δ,pos,err⟩ := each_wake B _ (half_pos p)
    obtain ⟨n,R,b⟩ := ref r
    refine ⟨n,R,B,?_⟩
    filter_upwards [t,b,cal n δ pos] with i e u a
    obtain ⟨N,x,hx,m,t⟩ := e
    choose y f g b using fun j => u _ (hx j).2
    refine ⟨N,y,fun j => ⟨f j,g j⟩,m,?_⟩
    intro w h d hp ha o
    have s : gap ((beacon c).flood x () w h) (P.flood y d w h) ≤ ε/2 * c.unit i * h := by
      refine (gap_sup ..).trans ((Finset.sum_le_sum ?_).trans (err _ _ _ _ (c.unit_pos i) hp m))
      intro j _
      change gap (buoy c i (c.cut i (x j)) ..) _ ≤ _
      rw [b j]
      exact (a _ (f j) _ _ _ hp ha o).2
    refine (gap_triangle ..).trans ((add_le_add (t w h () hp ha trivial) s).trans ?_)
    have h' := mul_le_mul_of_nonneg_left (le_max_left h 1)
      (mul_pos (half_pos p) (c.unit_pos i)).le
    linarith only [h']

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
