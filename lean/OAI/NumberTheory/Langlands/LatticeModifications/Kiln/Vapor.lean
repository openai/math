module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.BundleHall
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Waste
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Fog and cloud on actual cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open Supply Vacuum Dust
open Filter Topology
open scoped Ac

lemma rate_pos (r : RateCard) (X : Badges) : 0 < r.unit X := by
  apply Finset.prod_pos
  intro i _
  rw [RateCard.slot]; split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    exact (r.pos x).trans_le (Finset.le_sup' _ hx)
  · exact zero_lt_one

variable {A : Mirror.Gear}

private lemma small {m : ℕ} {h a u t : ℝ}
    (g : A.g.Grid m h) (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 ≤ u) (ht : 0 ≤ t)
    {V : A.N} {S : A.c.Cut V} (hp : A.c.shortfall S ≤ (a*t)*u) :
    Small A (A.g.slab h (g.atTime a) S) (h*u*t) := by
  rw [Small, mul_right_comm h, mul_assoc]
  rw [mul_assoc, A.c.shortfall_le] at hp
  exact g.deficit_top ha ha' (mul_nonneg ht hu) S hp

variable [SemiRotorKit.{0,0}]

lemma pays_waste (hA : A.On) {X Y Z E : A.N} {f : Mor (X ⊗ₒ Y) Z}
    {S : A.c.Cut (Y ⊗ₒ E)} {e} (he : A.c.rank E = 1) (hp : A.g.Pays f S e) :
    A.c.waste f S ≤ e :=
  sub_le_comm.mp (hp.offer hA.toReady (hA.floats he))

variable {b : Book A.N Badge} {r : RateCard} {X : Badges} {E : A.N} {a e t : ℝ}

lemma fog_waste {Y : Badges}
    (hA : A.On) (hf : Slabs A.g (Fog A b r X Y e t))
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a < 1)
    (he : A.c.rank E = 1)
    {S : A.c.Cut (b.v Y ⊗ₒ E)} (hp : A.c.shortfall S ≤ (a*t)*r.unit Y) :
    A.c.waste (b.mul X Y (X ∪ Y)) S ≤ e*r.unit X + a*A.c.rank (b.v (X ∪ Y)) := by
  obtain ⟨m,h,h₀,h₁,fog⟩ := hf
  have g : A.g.Grid m h := ⟨h₀,h₁⟩
  exact pays_waste hA he (g.pays he ha ha' (fog E he _ (A.g.slab_slim ..)
    (small g ha ha' (rate_pos ..).le ht hp)))

/-- Repetition indices. -/
abbrev Copies (r : RateCard) (X : Badges) {n : ℕ} (Y : Fin n → Badges) :=
  (j : Fin n) × Fin (r.copies X (Y j) n)

omit [SemiRotorKit] in
lemma copies_le (r : RateCard) (X Y : Badges) (n) :
    (r.copies X Y n : ℝ) ≤ r.unit X / (n * r.unit Y) :=
  Nat.floor_le (div_nonneg (rate_pos ..).le
    (mul_nonneg (Nat.cast_nonneg _) (rate_pos ..).le))

lemma cloud_waste {n : ℕ} {Y Z : Fin n → Badges}
    (hA : A.On) (hc : Slabs A.g (Cloud A b r X Y Z e t))
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a < 1)
    (he : A.c.rank E = 1)
    {S : ∀ j, A.c.Cut (b.v (Z j) ⊗ₒ E)} (hp : ∀ j, A.c.shortfall (S j) ≤ (a*t)*r.unit X) :
    A.c.waste (Insert.bundle (fun j : Copies r X Y => b.mul (Y j.1) (Z j.1) X))
        (A.c.stackCut (fun j : Copies r X Y => S j.1)) ≤
      e*r.unit X + a*A.c.rank (b.v X) := by
  obtain ⟨m,h,h₀,h₁,cloud⟩ := hc
  have g : A.g.Grid m h := ⟨h₀,h₁⟩
  have k := g.paysRow (P := S) he ha ha' (cloud E he _ (fun _ => A.g.slab_slim ..)
    (fun j => small g ha ha' (rate_pos ..).le ht (hp j)))
  exact pays_waste hA he ((k.repeat_fin _ (fun j => copies_le ..)).bundle)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
