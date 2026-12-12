module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Scope

/-!
# Distance recovery from calls in just one orientation

Variant for approximate equality in a strip (K5).
Thanks to call reflection, the two-orientation recovery lemma suffices.
Credits as in `Scope`. See also uses of reflection in
`OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat.Deficit` and `OAI.NumberTheory.Transcendence.IteratedPeriods.Numeric.Bank`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice PeriodBounds

variable {X : Type*} [Lattice X] [Book X]
  {x y : X} {B t : ℝ}

lemma reverse_call_strip (h : Strip x y B) :
    call y x t = call x y (-t) - call x y (-B) + B - t := by
  have b : call y x B = 0 := call_eq_zero.mpr h.1
  linarith only [b, call_reflect y x t, call_reflect y x B, vol_shift y B, vol_shift y t]

variable {Y : Type*} [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y] {z w : Y}
  [MetricSpace X] [Priced X] [CAT.Space X] [CAT.Space Y]

variable {N ε R : ℝ}

namespace Strike

/-- Grid including reflections and the far left. -/
def halfGrid (s : Strike N ε) : Finset ℝ :=
  insert (-N) (s.grid ∪ s.grid.image (-·))

theorem recover_forward (s : Strike N ε) (hR : 0 < R)
    (l : Strip x y (N*R)) (r : Strip z w (N*R))
    (h : ∀ t ∈ s.halfGrid, |call x y (t*R) - call z w (t*R)| ≤ s.δ / 2 * R) :
    (signalOf x y R).Below (signalOf z w R) ε := by
  apply s.recover hR (.of_strip l) (.of_strip r)
  intro b t ht
  simp only [signalOf]
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hR]
  cases b
  · have e : t ∈ s.halfGrid :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
    refine (abs_sub_le_iff.mp (h t e)).1.trans ?_
    gcongr
    linarith only [s.pos]
  · have m : -t ∈ s.halfGrid := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,ht,rfl⟩))
    have hi := (abs_sub_le_iff.mp (h _ m)).1
    have lo := (abs_sub_le_iff.mp (h _ (Finset.mem_insert_self ..))).2
    rw [neg_mul] at hi lo
    change call y x _ - call w z _ ≤ _
    rw [reverse_call_strip l, reverse_call_strip r]
    linear_combination hi + lo

theorem forward_distance (s : Strike N ε) (hR : 0 < R)
    (l : Strip x y (N*R)) (r : Strip z w (N*R))
    (h : ∀ t ∈ s.halfGrid, |call x y (t*R) - call z w (t*R)| ≤ s.δ / 2 * R) :
    |dist x y - dist z w| ≤ ε * R := by
  rw [← div_le_iff₀ hR]
  rw [← abs_of_pos hR, ← abs_div, sub_div, abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (s.recover_forward hR l r h).d
  · exact sub_le_iff_le_add'.mpr (s.recover_forward hR r l
      (fun t ht => (abs_sub_comm ..).trans_le (h t ht))).d

end Strike

end OAI.NumberTheory.Transcendence.VolumeComparison
