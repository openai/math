module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Sail
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossJoin

/-!
# Concatenation of tagged rises

Through a fixed height H at each stage. The steps may be unequal:
the end of the left rise need only fit below the start on the right.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


open scoped Ac
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  {v : Viewport U} {X Y Z : Aerial C}

variable {ι : Type*}

/-- Sail grid, holding center and moved positions. -/
structure Crossing (X : Aerial C) (v : Viewport U) (ι : Type*) where
  center : Sail X v
  side : ι → Sail X v

def wall (x : Crossing X v ι) (M : ℝ) (p : ι → ℝ) (u : ι) :=
  curtain (x.side u) M (p u)

/-- Overshoot control: affordable through H.
Extra M is only used for expensive landing. -/
def Landed (x : Sail X v) (H M : ℝ) (a : X.Pic v) :=
  a ≤ curtain x M H

/-- Ride a tag, modulo curtains, from fee s to t. -/
def Ride (x : Crossing X v ι) (A : Finset ι) (p : ι → ℝ)
    (H M : ℝ) (a : X.Pic v) (s t : ℝ) :=
  x.center.high s ≤ lower (H-t) a ⊔ A.sup (wall x M p)

variable {A B D : Finset ι} {p : ι → ℝ} {H M N : ℝ} {a : X.Pic v} {b : Y.Pic v}

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (e : Aerial.Pairing X Y Z)


lemma Landed.cross {x : Sail X v} {y : Sail Y v} {z : Sail Z v}
    (h : 0 ≤ H) (c : Convoy e x y z)
    (ha : Landed x H M a) (hb : Landed y H N b) :
    Landed z H (M+N) (e.cross v H a b) :=
  c.pay e h le_rfl le_rfl ha hb rfl

lemma Ride.concat
    {x : Crossing X v ι} {y : Crossing Y v ι} {z : Crossing Z v ι}
    (h : 0 ≤ H) (n : 0 ≤ N) (hp : ∀ i ∈ D, p i ≤ H)
    (c : Convoy e x.center y.center z.center)
    (cx : ∀ i ∈ A, i ∈ D ∧ Convoy e (x.side i) y.center (z.side i))
    (cy : ∀ i ∈ B, i ∈ D ∧ Convoy e x.center (y.side i) (z.side i))
    {s t u w : ℝ} (hs : s ≤ H) (ht : t ≤ H) (tu : t ≤ u) (hw : w ≤ H)
    (ha : Landed x.center H M a) (hb : Landed y.center H N b)
    (hx : Ride x A p H M a s t) (hy : Ride y B p H N b u w) :
    Ride z D p H (M+N) (e.cross v H a b) s w := by
  have fx := (x.center.film h le_rfl).sub ha
  have fy := (y.center.film h le_rfl).sub hb
  have gy := y.center.dear.film h le_rfl
  unfold Ride
  rw [c.dear, e.duo_stretch x.center.dear y.center.dear h hs]
  apply e.carry_left gy hx
  · exact (x.center.film h ht).sub (x.center.spot ha ht)
  · rw [e.lower_left fx gy, ← e.lower_right fx gy, y.center.dear.slide _ (sub_nonneg.mpr ht), sub_sub_cancel]
    apply e.carry_right fx ((y.center.dear.mono tu).trans hy)
    · exact (y.center.film h hw).sub (y.center.spot hb hw)
    · rw [e.lower_right fx fy]
      exact le_sup_left
    · intro i hi
      obtain ⟨hi, g⟩ := cy i hi
      exact ⟨(y.side i).film h (hp i hi), le_sup_of_le_right <|
        le_trans (g.pay e h le_rfl (hp i hi) ha le_rfl (add_comm ..))
          (Finset.le_sup (f := wall z (M+N) p) hi)⟩
  · intro i hi
    obtain ⟨hi, g⟩ := cx i hi
    exact ⟨(x.side i).film h (hp i hi), le_sup_of_le_right <|
      le_trans (g.pay e h (hp i hi) le_rfl le_rfl (y.center.paid n) rfl)
        (Finset.le_sup (f := wall z (M+N) p) hi)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
