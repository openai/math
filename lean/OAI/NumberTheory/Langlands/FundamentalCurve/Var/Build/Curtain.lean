module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame


/-!
# Curtains: anchor family and row-indexed pins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable {α β : Type} [Fintype α] [Fintype β]

open Rule Finset

variable [Ready t] {ι κ : Type}

/-- The stay cables of one chip, in given rows. -/
def Chip.arm (x : Chip T α) (a : α → ι) (j : ι) : Rule T.d ι :=
  univ.inf fun k ↦ cable j (a k) (x.ray k).wave

lemma Chip.arm_place (x : Chip T α) (f : α ↪ β) (a : β → ι) (j : ι) :
    (x.place f).arm a j = x.arm (a ∘ f) j := by
  apply eq_of_forall_le_iff
  intro r
  simp only [arm, Finset.le_inf_iff, mem_univ, forall_true_left]
  constructor
  · intro h k; simpa using h (f k)
  · intro h k
    by_cases l : k ∈ Set.range f
    · obtain ⟨k,rfl⟩ := l
      rw [place_at]
      exact h k
    rw [place_off x l, Ray.wave_zero, cable_zero]
    exact le_top

lemma relabel_arm (x : Chip T α) (a : α → ι) (j : ι) (f : ι → κ) :
    (x.arm a j).relabel f = x.arm (f ∘ a) (f j) := by
  simp [Chip.arm, Function.comp]

variable (x : β → Chip T α)

/-- Pin stays in prescribed rows. -/
def curtain (a : α → ι) (b : β → ι) : Rule T.d ι :=
  univ.inf fun j ↦ (x j).arm a (b j)

lemma relabel_curtain (a : α → ι) (b : β → ι) (f : ι → κ) :
    (curtain x a b).relabel f = curtain x (f ∘ a) (f ∘ b) := by
  simp [curtain,relabel_arm]

lemma le_curtain (r : Rule T.d ι) (a : α → ι) (b : β → ι) :
    r ≤ curtain x a b ↔ ∀ j, r ≤ (x j).arm a (b j) := by
  simp [curtain, Finset.le_inf_iff]

lemma curtain_unit (y : Unit → Chip T α) (a : α → ι) (b : Unit → ι) :
    curtain y a b = (y ()).arm a (b ()) := by
  apply eq_of_forall_le_iff; intro r; rw [le_curtain]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

variable {γ : Type} [Fintype γ]

lemma curtain_split (y : β ⊕ γ → Chip T α) (a : α → ι) (b : β ⊕ γ → ι) :
    curtain y a b =
      curtain (y ∘ Sum.inl) a (b ∘ Sum.inl) ⊓ curtain (y ∘ Sum.inr) a (b ∘ Sum.inr) := by
  apply eq_of_forall_le_iff; simp [le_curtain, le_inf_iff]

lemma Frame.fence_range (F : Frame T α β) (S : Set β)
    (f : γ → β) (h : S = Set.range f) :
    fence F.p S = curtain (F.chip ∘ f) Sum.inl (Sum.inr ∘ f) := by
  apply eq_of_forall_le_iff
  intro r
  simp [fence_iff,h,le_curtain,Chip.arm, Finset.le_inf_iff,Frame.p]

lemma Frame.wall_eq (F : Frame T α β) :
    wall F.p = curtain F.chip Sum.inl Sum.inr :=
  F.fence_range _ id (by simp)

lemma curtain_graph :
    curtain x Sum.inl Sum.inr = graph (Frame.bare x).P := by
  rw [Frame.bare_graph, Frame.wall_eq]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
