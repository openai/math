module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Plains
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honors
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-!
# Annual comparison of earning cubes

A comparison via inverse tapes, when annual widths coincide.
In particular, placing at a word: read the test on the placed box
or the corresponding tour through words.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube Filter
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}

/-- Station permits stepping up a Swell. -/
def FloatsBox (M : Machine I) (s : Station I) :=
  ∀ {n} {φ : Flight M n} {x u y a m c}, φ.Valid s u → Swell M s x a y m c →
    apartFrom s a.use φ.all → s.Before φ.all (fun i => (m i).word) →
    ∀ j, Swell M s (rates x u j) (a.mul (φ.load j))
      (fun i => rates (y i) u j) m c

namespace Wage

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]

section

variable {U : UFrame I} {p : Lamps M} {w : Wage U p Z}

lemma Accord.mk_match {a a' x b x' b'}
    {f : Mor (meal U p a) (meal U p a')} {g : Mor (meal U p a') (meal U p a)}
    (h : w.Accord x b x' b' f) (h' : w.Accord x' b' x b g)
    (l : f ≫ₐ g = aid _) (r : g ≫ₐ f = aid _) :
    w.Match x b x' b' f := by
  have rev {T T'} (k : g.push T' ≤ T) : T' ≤ f.push T := by
    have k := f.push_mono k
    rwa [← Mor.seq_push, r, Mor.aid_push] at k
  exact ⟨h.src,h.tgt,⟨g,l,r⟩,fun z => le_antisymm (h.sends z) (rev (h'.sends z)),
    le_antisymm h.carries (rev h'.carries)⟩

end

variable {s : Station I} {p : Lamps M} {w : Wage s.U p Z}

lemma Seats.compare (h : Seats s w) {x b} (pose : w.pose x b)
    {a y m c a' y' m' c'}
    (ha : Swell M s x a y m c)
    (ha' : Swell M s x a' y' m' c')
    (eq : y =ᶠ[s.U.f] y')
    {f : Tape M a a'} {g : Tape M a' a}
    (l : (f.seq g).Same s.U (Tape.id _ _))
    (r : (g.seq f).Same s.U (Tape.id _ _)) :
    w.Match x b x b (mealMap s.U p f) := by
  have A := h.full pose ha
  have B := h.full pose ha'
  refine ((h.same pose ha ha' eq.le f).accord A B).mk_match
    ((h.same pose ha' ha eq.symm.le g).accord B A) ?_ ?_
  · rw [← mealMap_seq _ _ (h.fits ha'), mealMap_congr p l, mealMap_id]
  · rw [← mealMap_seq _ _ (h.fits ha), mealMap_congr p r, mealMap_id]

variable [s.U.CI]

theorem Seats.honors_compare (h : Seats s w)
    {x : Vtx n → Qty} {b : Vtx n → ℚ} (pose : ∀ j, w.pose (x j) (b j))
    {A B : Box M n}
    (valid : ∀ j, ∃ y m c y' m' c',
      Swell M s (x j) (A.obj j) y m c ∧
      Swell M s (x j) (B.obj j) y' m' c' ∧
      y =ᶠ[s.U.f] y')
    (comp : ∀ᶠ i in s.U.f, A.compare B i) :
    w.Honors A x b ↔ w.Honors B x b := by
  choose! fi gi l r sq using (show ∀ i, A.compare B i → A.compare B i from fun _ => id)
  let f j : Tape M (A.obj j) (B.obj j) := fun i => fi i j
  let g j : Tape M (B.obj j) (A.obj j) := fun i => gi i j
  refine honors_iff (i := fun j => mealMap s.U p (f j)) (fun j => ?_) (fun v t e => ?_)
  · obtain ⟨_,_,_,_,_,_,u,z,eq⟩ := valid j
    exact h.compare (pose j) u z eq (g := g j)
      (comp.mono fun i h => l i h j) (comp.mono fun i h => r i h j)
  · obtain ⟨_,_,_,_,_,_,u,_,_⟩ := valid t
    obtain ⟨_,_,_,_,_,_,_,z,_⟩ := valid v
    rw [← mealMap_seq _ _ (h.fits u), ← mealMap_seq _ _ (h.fits z)]
    exact mealMap_congr _ (comp.mono fun i h => (sq i h v t e).symm)

variable {v : Viewer M} {wg : Wage s.U v.lamp Z}

theorem Seats.works_iff (h : Seats s wg) (floats : FloatsBox M s)
    {u : Qty} {g : ℚ} (step : wg.Stride u g)
    {φ : Flight M n} (valid : φ.Valid s u)
    {x b} (pose : wg.pose x b)
    {A E m y c}
    (start : Swell M s x (Batch.word A E) y m c)
    (apart : ∀ᶠ i in s.U.f, Disjoint (A i) (φ.all i))
    (before : s.Before φ.all (fun i => (m i).word))
    (through : ∀ j, Swell M s (rates x u j) (ticket (φ.way A j) E φ.ped)
      (fun i => rates (y i) u j) m c) :
    wg.Works s v u g φ x b (Batch.word A E) ↔
      wg.Honors (φ.tour (φ.way A) E) (rates x u) (rates b g) := by
  refine h.honors_compare (x := rates x u) (b := rates b g)
    (fun _ => step.repeat_pose pose _) (fun j => ?_) (φ.compare_way v valid apart E)
  exact ⟨_,_,_,_,_,_, floats valid start (by rwa [Batch.use_word]) before j,
    through j, .rfl⟩

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
