module

public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape

/-!
# Plates for P7 interpolation

Time interval, constant thickness. Also versions restricted to one label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

/-- Flat band. -/
@[ext] structure Plate where
  lo : ℝ
  hi : ℝ
  a : ℝ

namespace Plate

variable (b : Plate)

def X (K : Sky) (s : Side) : Shape K :=
  ⟨s, Profile.slab b.lo b.hi b.a⟩

def col {K : Sky} (s : Side) (g : K.G) : Shape K :=
  ⟨s, Profile.bar b.lo b.hi (measurableSet_singleton g) b.a⟩

def U : ℝ := Real.exp b.lo

structure OK : Prop where
  age : 0 < b.a
  lt : b.lo < b.hi
  short : b.hi ≤ b.lo + 1/10

theorem col_mask {K : Sky} (s : Side) (g : K.G) : (b.col s g).Mask (b.X K s) :=
  .of_forall fun z => by
    simp only [col, X, Profile.slab, Profile.coe_bar]
    by_cases h : z ∈ TimeGroup.rect b.lo b.hi {g}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
      · simp
      · exact ⟨h.1, trivial⟩
    · simp [Set.indicator_of_notMem h]

theorem partition (K : Sky) [Fintype K.G] (s : Side) :
    (b.X K s).Partition (b.col s) where
  side _ := rfl
  mask := b.col_mask s
  ae := .of_forall fun z => by
    simp only [col, X, Profile.slab, Profile.coe_bar]
    rw [Finset.sum_eq_single z.2]
    · simp [Set.indicator]
    · intro g _ hg
      apply Set.indicator_of_notMem
      exact fun h => hg (Set.mem_singleton_iff.mp h.2).symm
    · simp

end Plate

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
