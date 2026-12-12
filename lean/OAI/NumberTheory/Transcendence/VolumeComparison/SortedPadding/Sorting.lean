module

public import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.Packets
import OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding.Width
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.BalancedProducts

/-!
# Padding: laying out by temperature

At any nonzero temperature (layout with step one; formatted), the cable-layout leg has size exactly
the power of the radix for the digit count from inventory. Use
equality of total sizes to recover equality also at the zero-temperature
leg; this allows us to handle the O wires (at zero) with no special
conditions on their size.

Using FlagTests.Colors. Similar count to FlagTests.Emboss, and compare
also e.g. FlagTests.Peel splitting off a site.

Credits and reference as in ApproximationWitness.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding

open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped Classical

variable {ι : Type} {X : Reg ι} {L : ℕ} {T : ℝ}

open PeriodBounds FlagTests Tensor

lemma save (g h : PortLayout) (ports : Nat.card g.port = Nat.card h.port)
    (away : ∀ y : ℝ, y ≠ 0 → color g y = color h y) :
    color g = color h := by
  funext y
  by_cases hy : y ≠ 0
  · exact away y hy
  replace hy := not_not.mp hy
  subst y
  let Rest (m : PortLayout) := ∀ y : {y : ℝ // y ≠ 0}, m.net.Leg y
  have rest : Nat.card (Rest g) = Nat.card (Rest h) :=
    Nat.card_congr <| Equiv.piCongrRight fun y =>
      Classical.choice (Finite.card_eq.mp (away y y.property))
  have size (m : PortLayout) : Nat.card m.port = color m 0 * Nat.card (Rest m) := by
    rw [color, ← Nat.card_prod]
    exact Nat.card_congr <| m.net.legEquiv.trans (Equiv.piSplitAt 0 _)
  rw [size g, size h, rest] at ports
  exact Nat.mul_right_cancel
    (Nat.pos_of_mul_pos_left (show 0 < color h 0 * Nat.card (Rest h) by
      rw [← size]; exact Nat.card_pos)) ports

lemma count_pair {Y : Reg ι} (b : Cable X) (c : Cable Y) (i : ι)
    {y : ℝ} (hy : y ≠ 0) :
    (inventory L i (b.tensor c)).count y =
      (inventory L i b).count y + (inventory L i c).count y := by
  simp [inventory, Multiset.count_replicate, hy.symm]

lemma calculates {y : ℝ} (hy : y ≠ 0) (b : Cable X) (hb : b.Format L T) (i : ι) :
    color (b.modem 1 i) y = L ^ (inventory L i b).count y := by
  induction b with
  | O X =>
    refine (color_atom (X i) 0 y).trans ?_
    simp [inventory, Multiset.count_replicate, hy, hy.symm]
  | wire X t =>
    refine (color_atom (X i) (1 * t i) y).trans ?_
    rw [one_mul, inventory, Multiset.count_replicate]
    simp only [eq_comm (a := y)]
    split
    · exact powered_width hb.1 i
    · rw [pow_zero]
  | tensor b c ih jh =>
    refine (color_prod (b.modem 1 i) (c.modem 1 i) y).trans ?_
    rw [ih hb.1, jh hb.2, count_pair b c i hy, pow_add]
  | perm e b ih =>
    refine Eq.trans ?_ (ih hb)
    exact Nat.card_congr <| Quotient.congr (e i).symm fun _ _ => Iff.rfl

lemma padding_count (l : List (Slot X)) (b : Cable X) (i : ι)
    {y : ℝ} (hy : y ≠ 0) :
    (inventory L i (pad l b)).count y = (added L l i b).count y := by
  induction l with
  | nil => simp [pad, inventory, Multiset.count_replicate, hy.symm, added]
  | cons s l ih =>
    change (inventory L i ((Cable.wire _ _).tensor (pad l b))).count y = _
    rw [count_pair _ _ i hy, ih, inventory]
    simp [added]

lemma shift (b : Cable X) (i : ι) (step : ι → ℝ) :
    (b.layout 1 i).map (step i * ·) = b.layout step i := by
  induction b <;> simp [*]

/-- Relabeling any two of the layouts after padding. -/
public lemma same_layout (l : List (Slot X)) (b c : Cable X)
    (hb : (b.tensor (pad l b)).Format L T)
    (hc : (c.tensor (pad l c)).Format L T)
    (meet : ∀ i, inventory L i b + added L l i b = inventory L i c + added L l i c) :
    ∃ π : ∀ i, Equiv.Perm (X i × reg l i),
      ∀ step i,
        ((b.tensor (pad l b)).perm (Y := X.prod (reg l)) π).layout step i =
          (c.tensor (pad l c)).layout step i := by
  let B := b.tensor (pad l b)
  let C := c.tensor (pad l c)
  have key (i : ι) : color (B.modem 1 i) = color (C.modem 1 i) := by
    refine save _ _ rfl ?_
    intro y hy
    rw [calculates hy B hb, calculates hy C hc]
    unfold B C
    rw [count_pair b _ i hy, count_pair c _ i hy, padding_count l b i hy,
      padding_count l c i hy, ← Multiset.count_add, meet i, Multiset.count_add]
  choose e he using fun i => local_of_color (key i)
  refine ⟨e, ?_⟩
  intro step i
  have hh : (C.layout 1 i).Local (B.layout 1 i) (e i).symm := (he i).symm
  replace hh := hh.map (step i * ·)
  rw [shift, shift] at hh
  exact ((Layout.local_equiv_iff _).mp hh).symm

end OAI.NumberTheory.Transcendence.VolumeComparison.SortedPadding
