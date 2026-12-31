module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Recipe

/-!
# Locality of a physical offer at one pose
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Supply ArithmeticIntersections Arith
open Duration

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
variable {Z' : Finset ℕ} {v : Venue l y}

structure Coincide (w : Sigils) (c : Col → S.clock.Color) (s : Col → Bool) (P : v.Pose Z)
    (c' : Col → S.clock.Color) (s' : Col → Bool) (Q : v.Pose Z') : Prop where
  color : ∀ b ∈ w.forget, c b.col = c' b.col
  side : ∀ b ∈ w.forget, s b.col = s' b.col
  left : w.forget.slots ⊆ Z
  right : w.forget.slots ⊆ Z'
  pair : ∀ i (hi : i ∈ w.forget.slots), P.pair ⟨i, left hi⟩ = Q.pair ⟨i, right hi⟩
  offset : ∀ b ∈ w.forget, P.offset b = Q.offset b

variable {w : Sigils} {c c' : Col → S.clock.Color} {s s' : Col → Bool}
  {P : v.Pose Z} {Q : v.Pose Z'} (h : Coincide w c s P c' s' Q)

local notation "t" => (Terrain.mk c s v)
local notation "u" => (Terrain.mk c' s' v)

namespace Coincide

include h

lemma songs {b} (hb : b ∈ w.forget) (hP : b.slot ∈ Z) (hQ : b.slot ∈ Z') :
    P.songs (t).sched b hP = Q.songs (u).sched b hQ := by
  funext m j
  simp only [Venue.Pose.songs, Venue.Pose.site, Terrain.sched]
  rw [h.color b hb, h.side b hb, h.offset b hb, h.pair _ (Finset.mem_image_of_mem _ hb)]

variable {K : LabelKit} {R : RateAtlas K}

theorem rectangle [GenericKit.{0}]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    (D : Vox R p C) :
    D.rect t w P = D.rect u w Q := by
  apply Weaver.tuck_congr
  intro i hi
  have hb : i.1 ∈ w.forget := Finset.mem_image_of_mem _ hi
  have hs : i.1.slot ∈ w.forget.slots := Finset.mem_image_of_mem _ hb
  rw [D.signalCut_eq _ _ _ _ _ _ (h.left hs), D.signalCut_eq _ _ _ _ _ _ (h.right hs),
    h.songs hb _ (h.right hs)]

/-- Same offer in the arithmetic room. -/
theorem printed [HaveSys] {B : Base} {T : PlaceTower} [LengthComplete B.R.G]
    (f : Festival B T R)
    {d d' : Badge → ℝ} (hd : ∀ b ∈ w.forget, d b = d' b) (r : ℝ) :
    printout f t w P d r = printout f u w Q d' r := by
  unfold printout
  congr 1
  apply batch_congr
  intro i hi
  have hb : i.1 ∈ w.forget := Finset.mem_image_of_mem _ hi
  have hs : i.1.slot ∈ w.forget.slots := Finset.mem_image_of_mem _ hb
  rw [tap, tap, dite_eq_left (h.left hs), dite_eq_left (h.right hs), hd _ hb, h.songs hb _ (h.right hs)]

end Coincide
end OAI.NumberTheory.Langlands.LatticeModifications.OZero
