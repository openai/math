module

public import Mathlib.Order.ModularLattice
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Meet of saturated packet conjunctions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build

open Finset

/-- Support calculus for rectangles in a tensor network. -/
structure Wiring (L σ : Type*) [Lattice L] [BoundedOrder L] where
  on_ : Set σ → L → Prop
  mono {S T x} : on_ S x → S ⊆ T → on_ T x
  inf {S x y} : on_ S x → on_ S y → on_ S (x ⊓ y)
  sup {S x y} : on_ S x → on_ S y → on_ S (x ⊔ y)
  bot {S} : on_ S ⊥
  top {S} : on_ S ⊤
  sep {S x y z} : on_ S x → on_ S y → on_ Sᶜ z → (x ⊔ y) ⊓ z ≤ x ⊔ y ⊓ z

namespace Wiring

variable {L σ ι : Type*} [Lattice L] [BoundedOrder L] (w : Wiring L σ)
variable {S : Set σ} {x y z : L}

lemma sups {s : Finset ι} {f : ι → L} (h : ∀ i ∈ s, w.on_ S (f i)) :
    w.on_ S (s.sup f) := sup_induction w.bot (fun _ a _ ↦ w.sup a) h

lemma infs {s : Finset ι} {f : ι → L} (h : ∀ i ∈ s, w.on_ S (f i)) :
    w.on_ S (s.inf f) := inf_induction w.top (fun _ a _ ↦ w.inf a) h

variable [IsModularLattice L]

/- Knowing membership modulo a kernel, enough to prove goal on a lift. -/
omit [BoundedOrder L] in
private lemma lift {k : L} (h : x ≤ k ⊔ y) (u : k ≤ z)
    (p : ∀ b, b ≤ y → b ≤ k ⊔ x → b ≤ z) : x ≤ z :=
  calc
    _ ≤ (k ⊔ y) ⊓ (k ⊔ x) := le_inf h le_sup_right
    _ ≤ k ⊔ y ⊓ (k ⊔ x) := sup_inf_le_assoc_of_le _ le_sup_left
    _ ≤ _ := sup_le u (p _ inf_le_left inf_le_right)

lemma restore {b k r : L} (K : w.on_ S k) (R : w.on_ S r)
    (d : Disjoint k r) (Z : w.on_ Sᶜ z) (br : b ≤ r) (bk : b ≤ k ⊔ z) :
    b ≤ z := by
  have h : b ≤ k ⊔ (r ⊓ z) := by
    apply lift bk le_sup_left
    intro b' bz hb
    exact (le_inf (hb.trans (sup_le_sup_left br _)) bz).trans (w.sep K R Z)
  refine (le_inf br h).trans ?_
  rw [← inf_sup_assoc_of_le _ inf_le_left, disjoint_iff.mp d.symm, bot_sup_eq]
  exact inf_le_right

private lemma satPair {k l b : L} (mk : w.on_ S k) (ml : w.on_ Sᶜ l)
    (mx : w.on_ S x) (my : w.on_ Sᶜ y)
    (bx : b ≤ k ⊔ l ⊔ x) (by' : b ≤ k ⊔ l ⊔ y) :
    b ≤ k ⊔ l ⊔ (x ⊓ y) := by
  have h : b ≤ k ⊔ l ⊔ ((k ⊔ x) ⊓ (l ⊔ y)) := by
    refine (le_inf by' bx).trans ?_
    rw [sup_assoc, sup_inf_assoc_of_le _ (le_sup_left.trans le_sup_left),
      sup_assoc k l ((k ⊔ x) ⊓ _)]
    apply sup_le_sup_left
    rw [sup_comm k l, sup_assoc, inf_comm,
      sup_inf_assoc_of_le _ le_sup_left]
  refine h.trans (sup_le le_sup_left ((w.sep mk mx (w.sup ml my)).trans ?_))
  rw [sup_assoc]
  apply sup_le_sup_left
  rw [inf_comm, inf_comm x y]
  exact w.sep ml my (by simpa using mx)

variable {s : Finset ι} {F : ι → Set σ} {k r : ι → L}

private lemma satInf (mk : ∀ i ∈ s, w.on_ (F i) (k i))
    (mr : ∀ i ∈ s, w.on_ (F i) (r i))
    (ff : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → F j ⊆ (F i)ᶜ)
    (h : ∀ i ∈ s, x ≤ s.sup k ⊔ r i) :
    x ≤ s.sup k ⊔ s.inf r := by
  classical
  suffices ∀ t ⊆ s, x ≤ s.sup k ⊔ t.inf r from this s (by rfl)
  intro t
  induction t using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
    rw [insert_subset_iff, inf_insert]
    rintro ⟨his, hts⟩
    have e : k i ⊔ (s.erase i).sup k = s.sup k := by
      rw [← sup_insert, insert_erase his]
    rw [← e]
    refine w.satPair (mk i his) (w.sups ?_) (mr i his) (w.infs ?_) ?_ ?_
    · intro j hj
      obtain ⟨n, js⟩ := mem_erase.mp hj
      exact w.mono (mk j js) (ff i his j js n)
    · exact fun j hj ↦ w.mono (mr j (hts hj))
        (ff i his j (hts hj) (ne_of_mem_of_not_mem hj hi))
    · rw [e]; exact h i his
    · rw [e]; exact ih hts

/-- Restore one kernel after another. The relation `r i` can be an edge
constraint touching vertices touched also by `r j`: only the actual
kernel-supports of others need be separate. -/
lemma restoreMany
    (mk : ∀ i ∈ s, w.on_ (F i) (k i)) (mr : ∀ i ∈ s, w.on_ (F i) (r i))
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → w.on_ (F i)ᶜ (k j))
    (d : ∀ i ∈ s, Disjoint (k i) (r i))
    (Z : ∀ i ∈ s, w.on_ (F i)ᶜ z)
    (xr : ∀ i ∈ s, x ≤ r i)
    (xz : x ≤ s.sup k ⊔ z) : x ≤ z := by
  classical
  induction s using Finset.induction with
  | empty => simpa using xz
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at mk mr cross d Z xr
    apply ih mk.2 mr.2 (fun a ha ↦ (cross.2 a ha).2) d.2 Z.2 xr.2
    rw [sup_insert, sup_assoc] at xz
    exact w.restore mk.1 mr.1 d.1 (w.sup
      (w.sups fun j hj ↦ cross.1.2 j hj (ne_of_mem_of_not_mem hj hi).symm) Z.1)
      xr.1 xz

private lemma trim {k r : L} (mk : w.on_ S k) (mr : w.on_ S r)
    (d : Disjoint k r) (mz : w.on_ Sᶜ z)
    (xr : x ≤ r) (yr : y ≤ r) (h : x ≤ k ⊔ z ⊔ y) : x ≤ z ⊔ y := by
  refine (le_inf xr h).trans ?_
  rw [← inf_sup_assoc_of_le _ yr]
  exact sup_le_sup_right (w.restore mk mr d mz inf_le_left inf_le_right) _

omit [IsModularLattice L] [BoundedOrder L] in
private lemma thru {k : L} (h : x ≤ k ⊔ y) (g : y ≤ k ⊔ z) : x ≤ k ⊔ z :=
  h.trans (sup_le le_sup_left g)

/-- A meet of saturated solo constraints implies the saturated joint one,
also allowing one additional crossing constraint `J`.

`F i` is territory of packet i *plus* its active slots. `S` is base.
`k i, k₀` are exit kernels for the packet and base resp.
`r i, r₀` are restoring relations on F i, S disjoint from those kernels.
`join` means that for joint one need only know J plus each single-packet-local
consequence of the corresponding solo. E.g. an edge touching at most
one F i can be certified by that i. -/
theorem packetMeet {solo : ι → L} {k₀ r₀ J joint : L}
    (ne : s.Nonempty)
    (mk₀ : w.on_ S k₀) (mr₀ : w.on_ S r₀)
    (d₀ : Disjoint k₀ r₀)
    (away : ∀ i ∈ s, w.on_ Sᶜ (k i))
    (ff : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → F j ⊆ (F i)ᶜ)
    (mk : ∀ i ∈ s, w.on_ (F i) (k i)) (mr : ∀ i ∈ s, w.on_ (F i) (r i))
    (d : ∀ i ∈ s, Disjoint (k i) (r i))
    (j₀ : w.on_ Sᶜ J) (j : ∀ i ∈ s, w.on_ (F i)ᶜ J)
    (solo₀ : ∀ i ∈ s, solo i ≤ r₀) (solor : ∀ i ∈ s, solo i ≤ r i)
    (join : ∀ y, y ≤ J → (∀ i ∈ s, ∀ c, solo i ≤ c →
      (∀ j ∈ s, j ≠ i → w.on_ (F j)ᶜ c) → y ≤ c) → y ≤ joint)
    (h : ∀ i ∈ s, x ≤ k₀ ⊔ s.sup k ⊔ solo i)
    (hJ : x ≤ k₀ ⊔ s.sup k ⊔ J) : x ≤ k₀ ⊔ s.sup k ⊔ joint := by
  classical
  -- Lift to r₀ modulo total kernel. Can then remove k₀.
  obtain ⟨i, hi⟩ := ne
  apply lift ((h i hi).trans (sup_le_sup_left (solo₀ i hi) _)) le_sup_left
  clear i hi
  intro b br bx
  have bsolo (i) (hi : i ∈ s) : b ≤ s.sup k ⊔ solo i :=
    w.trim mk₀ mr₀ d₀ (w.sups away) br (solo₀ i hi) (thru bx (h i hi))
  have bJ : b ≤ s.sup k ⊔ J :=
    w.restore mk₀ mr₀ d₀ (w.sup (w.sups away) j₀) br (by rw [← sup_assoc]; exact thru bx hJ)
  -- Lift further to all r.
  apply lift (w.satInf mk mr ff fun i hi ↦
    (bsolo i hi).trans (sup_le_sup_left (solor i hi) _)) (le_sup_right.trans le_sup_left)
  intro y yr yb
  rw [Finset.le_inf_iff] at yr
  have cross (i) (hi : i ∈ s) (j) (hj : j ∈ s) (n : i ≠ j) : w.on_ (F i)ᶜ (k j) :=
    w.mono (mk j hj) (ff i hi j hj n.symm)
  refine le_sup_of_le_right (join y
    (w.restoreMany mk mr cross d j yr (thru yb bJ)) ?_)
  intro i hi c hc oc
  -- Remove i-kernel from solo, then all other kernels from consequence.
  have yi : y ≤ (s.erase i).sup k ⊔ solo i := by
    apply w.trim (mk i hi) (mr i hi) (d i hi) _ (yr i hi) (solor i hi)
    · rw [← sup_insert, insert_erase hi]
      exact thru yb (bsolo i hi)
    · exact w.sups fun j hj ↦ cross i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
  have sub : s.erase i ⊆ s := erase_subset _ _
  exact w.restoreMany (fun a ha ↦ mk a (sub ha)) (fun a ha ↦ mr a (sub ha))
    (fun a ha b hb ↦ cross a (sub ha) b (sub hb))
    (fun a ha ↦ d a (sub ha)) (fun a ha ↦ oc a (sub ha) (mem_erase.mp ha).1)
    (fun a ha ↦ yr a (sub ha))
    (yi.trans (sup_le_sup_left hc _))

end Wiring
