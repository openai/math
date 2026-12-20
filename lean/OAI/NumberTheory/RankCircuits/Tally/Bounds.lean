module

public import OAI.NumberTheory.RankCircuits.Tally.Basic
public import OAI.NumberTheory.RankCircuits.Trop

/-!
# Bounds principle for sums

Lift inequalities, including approximate ones.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tally

open Growth
open Summator (Valid mass)

universe u v
variable {K : Type u} [Field K] [LinearOrder K] {ι : Sort v}

/-- A sum operator for which every valid function is, somewhere,
at least its average. `Q` can ask that "somewhere" be in a good set.
Two slots (`full` true/false, see `Ascend`).
-/
class Attains (S : (ι → K) → K) [Summator S] (full : Bool)
    (Q : outParam ((ι → Prop) → Prop)) : Prop where
  sure {p} : (∀ i, p i) → Q p
  bound {p f} : Q p → Valid S f →
    (mass S = 0 ∧ S f = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f ≤ mass S * f i)

namespace Attains

variable (S : (ι → K) → K) [Summator S] (full : Bool)
  {Q : (ι → Prop) → Prop} [t : Attains S full Q]
include t
variable {p : ι → Prop} {f g : ι → K}

theorem diff (h : Q p) (hf : Valid S f) (hg : Valid S g) :
    (mass S = 0 ∧ S f - S g = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f - S g ≤ mass S * (f i - g i)) := by
  have k := Sums.sub S (Sums.self S f hf) (Sums.self S g hg)
  rw [← k.eq]
  exact t.bound h k.valid

variable [IsStrictOrderedRing K]

theorem le (h : Q p) (hf : Valid S f) (hg : Valid S g) (r : ∀ i, p i → f i ≤ g i) :
    S f ≤ S g := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · trop only [k]
  · trop only [e,k,r i hi]

instance (priority := low) : Ascend S (· ≤ ·) full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := le S full h hf hg fun _ e => e

instance (priority := low) : Ascend S Eq full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := (le S full h hf hg fun _ e => e.le).antisymm
    (le S full h hg hf fun _ e => e.ge)

instance (priority := low) {m} [d : Display S m] : Ascend S (· < ·) full where
  Side := 0 < m
  Along := Q
  surely := t.sure
  lift pos {f g} hf hg h := by
    rw [d.eq_mass] at pos
    rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
    · exact (pos.ne' k.1).elim
    · trop only [e,k,hi]

theorem ale {s} (h : Q p) (hf : Valid S f) (hg : Valid S g)
    (small : mass S ≼ₐ[s] 1) (r : ∀ i, p i → f i ≤ₐ[s] g i) :
    S f ≤ₐ[s] S g := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · trop only [k]
  · trop only [e,small,k,r i hi]

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostLE s) full where
  Side := m ≼ₐ[s] 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h := ale S full h hf hg (d.eq_mass ▸ small) fun _ e => e

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostEq s) full where
  Side := m ≼ₐ[s] 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h :=
    (ale S full h hf hg (d.eq_mass ▸ small) fun _ e => e.le).antisymm
    (ale S full h hg hf (d.eq_mass ▸ small) fun _ e => e.symm.le)

end Attains
end OAI.NumberTheory.RankCircuits.Tally
