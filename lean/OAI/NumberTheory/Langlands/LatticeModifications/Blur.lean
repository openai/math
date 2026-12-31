module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Slots
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Projection onto selected slots by blurring the others

Given a packet, restrict the grade of each generator to the selected
slots, bundling the coefficient *of the omitted part of the grade*
into the auxiliary. Canonical arrow `Machine.unblur` goes **from**
blurred packet to original packet.

When slots split, this arrow exhibits blur as a right adjoint to
the inclusion of packets staying on the selected slots. It induces
an isomorphism on evaluations. This file addresses syntax.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply PIT Filter
open scoped Ac

namespace PIT.Grade

def onSlots (g : Grade) (S : Finset ℕ) : Grade :=
  fun t => if t.slot ∈ S then g t else 0

lemma onSlots_deg (A : Tokens) (S) : onSlots (deg A) S = deg (A.onSlots S) := by
  funext t
  by_cases h : t.slot ∈ S <;>
    simp [onSlots, h, deg, Tokens.mem_onSlots]

lemma stays_onSlots (g : Grade) (S) : (g.onSlots S).Stays S :=
  fun _ h => ite_eq_right h

lemma Stays.difference {g : Grade} {S T} (h : g.Stays (S ∪ T)) :
    Stays (g - g.onSlots S) T := by
  intro t n
  by_cases k : t.slot ∈ S
  · simp [onSlots, k]
  · have e := h t (by simp [n, k])
    simp [onSlots, e]

end PIT.Grade

section
variable {N C : Ac.{0}} [Tensor N] (R : Graded N Grade)
  {F : AF N C} (a : Active F) (S : Finset ℕ)

namespace Atom

variable (x : Atom N Grade)

@[instance_reducible]
def blur : Atom N Grade :=
  ⟨x.g.onSlots S, x.aux ⊗ₒ R.v (x.g - x.g.onSlots S)⟩

def unblur : Ent R a (x.blur R S) x := Car.mk (aid _)

lemma blur_deg (h : deg (word x) = x.g) :
    deg ((word x).onSlots S) = (x.blur R S).g := by
  rw [← Grade.onSlots_deg, h]; rfl

lemma blur_word (h : deg (word x) = x.g) :
    word (x.blur R S) = (word x).onSlots S := by
  unfold word
  rw [← blur_deg R S x h, undeg_deg]; rfl

end Atom

namespace Pkt

variable (p : Pkt N Grade)

@[instance_reducible]
def blur : Pkt N Grade :=
  ⟨p.idx, fun j => (p.term j).blur R S⟩

def unblur : Mat R a (p.blur R S) p :=
  .cols (fun k => k) (fun k => (p.term k).unblur R a S)

lemma stays_blur : (p.blur R S).Stays S :=
  fun j => Grade.stays_onSlots (p.term j).g _

end Pkt
end

namespace PIT
variable {I : Type} (M : Machine I) (S : Finset ℕ)

namespace Machine
variable (b : Batch M.N)

@[instance_reducible]
def blur : Batch M.N := fun i => (b i).blur (M.R i) S

def unblur : Tape M (M.blur S b) b :=
  fun i => (b i).unblur (M.R i) (M.bench i).A S

lemma stays_blur {U : UFrame I} : (M.blur S b).Stays U S :=
  Eventually.of_forall fun i => Pkt.stays_blur (M.R i) S (b i)

end Machine

variable {M} {U : UFrame I} {b : Batch M.N} {s : Station I} {y : I → Qty} {x : Qty}

lemma Batch.Clean.blur_use (h : b.Clean U) :
    ∀ᶠ i in U.f, (M.blur S b).use i ⊆ (b.use i).onSlots S := by
  filter_upwards [h] with i hi
  apply Finset.biUnion_subset.mpr
  intro j _
  change PIT.word (((b i).term j).blur (M.R i) S) ⊆ _
  rw [Atom.blur_word _ _ _ (hi j)]
  exact Finset.filter_subset_filter _ (b.subset_use i j)

lemma Machine.blur_terms (h : ∀ᶠ i in U.f, ∀ j, let t := (b i).term j
      deg (word t) = t.g ∧ (word t).width = y i) :
    ∀ᶠ i in U.f, ∀ j, let t := (M.blur S b i).term j
      deg (word t) = t.g ∧ (word t).width = (y i).onSlots S := by
  filter_upwards [h] with i hi j
  set a := (b i).term j
  let t := a.blur (M.R i) S
  have e : word t = (word a).onSlots S := a.blur_word _ _ (hi j).1
  change deg (word t) = t.g ∧ (word t).width = _
  rw [e, Slots.width, (hi j).2]
  exact ⟨a.blur_deg _ _ (hi j).1, rfl⟩

lemma Near.sliceSlots (a : Near s y x) (k : 0 ≤ s.pad) :
    Near (s.onSlots S) (fun i => (y i).onSlots S) (x.onSlots S) where
  supports := Slots.supports a.supports _
  current := a.current.mono fun _ h => Slots.supports h _
  le := a.le.mono fun _ h => Slots.mono h _
  upper c ε hε := (a.upper c ε hε).mono fun _ h => by
    unfold Qty.onSlots
    split
    · exact h
    · exact add_nonneg (add_nonneg le_rfl k) hε.le

lemma Shoal.cleanBox (a : Shoal s x b) : b.Clean s.U := by
  obtain ⟨_, _, d⟩ := a.width
  exact d.mono fun _ h j => (h j).1

lemma Shoal.stays (a : Shoal s x b) : b.Stays s.U s.F.slots :=
  a.cleanBox.stays a.allowed

lemma Shoal.blur (a : Shoal s x b) (k : 0 ≤ s.pad) :
    Shoal (s.onSlots S) (x.onSlots S) (M.blur S b) where
  width := by
    obtain ⟨_, n, t⟩ := a.width
    exact ⟨_, n.sliceSlots S k, Machine.blur_terms S t⟩
  allowed := {
    valid := (a.cleanBox.blur_use S).mp (a.allowed.valid.mono fun _ h t =>
      t.trans ((Slots.subset _ _).trans h))
    fits := (a.cleanBox.blur_use S).mp (a.allowed.fits.mono fun _ h t =>
      (Slots.fits h S).mono t) }
  spare := a.spare.mono ((a.cleanBox.blur_use S).mono fun _ h => h.trans (Slots.subset _ _))

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
