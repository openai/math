module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.DebitBox
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.LossFrame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Burden
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Budget

/-!
# Rotor isolation for wound pieces

At a place, over a box with known frame (debit regularity and loss
laws), mixed ages with a common scalar fraction law yield exactly
the rotor comparison used in the budget inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price _root_.MeasureTheory

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : Arith} [R.Coherent] {v : R.Place} {b : ℝ}

structure CostFrame (s : Arith.Specialization v)
    (X Y : R.Bundle) (r w : ℝ) (P : Profile G → X.Cut)
    (I : FBand b) (c : G → ℝ) (d : PosReal) : Prop extends
    DebitBox X r w P I c, LossFrame s v.len X Y r w P I c d

def rotor (s : Arith.Specialization v) (X Y : R.Bundle) (P : Profile G → X.Cut)
    (I : FBand b) (A : G → Score Y.Cut) : ℝ :=
  s.burden (X.tensor Y) (scorePieces X Y P I A)

def scalarRotor (s : Arith.Specialization v) (X : R.Bundle) (P : Profile G → X.Cut)
    (I : FBand b) (a : G → ℝ) : ℝ :=
  X.debit (P (coat I a)) + v.weight * s.loss X (fun i => P (stamps I a i))

private lemma swap_disjoint {ι L : Type*} [Lattice L] {x y : ι → L} (h : x ≤ y)
    {m t u : Finset ι} (hd : Disjoint m t) (hu : ∀ i, i ∈ u ↔ i ∈ m ∨ i ∈ t) :
    swapIn x y m ⊔ swapIn x y t = swapIn x y u ∧ swapIn x y m ⊓ swapIn x y t = x := by
  have hd' := Finset.disjoint_left.mp hd
  constructor <;> funext i <;> by_cases hm : i ∈ m
  · simp [swapIn,hu,hm,hd' hm,h i]
  · by_cases ht : i ∈ t <;> simp [swapIn,hu,hm,ht,h i]
  · simp [swapIn,hm,hd' hm,h i]
  · by_cases ht : i ∈ t <;> simp [swapIn,hm,ht,h i]

namespace CostFrame

variable {s : Arith.Specialization v} {X Y : R.Bundle}
    {r w : ℝ} {P : Profile G → X.Cut} {I : FBand b} {c a : G → ℝ} {d : PosReal}
    (h : CostFrame s X Y r w P I c d)
    {A B : G → Score Y.Cut}

include h

lemma rotor_still (ha : a ∈ Set.Icc 0 c) :
    rotor s X Y P I (still a) = Y.rank * scalarRotor s X P I a := by
  have hl := h.loss_const a
  simp only [s.lossAt_len] at hl
  unfold rotor Arith.Specialization.burden scalarRotor
  rw [h.debit_still h.reader.neutral ha]
  unfold still
  rw [hl]
  ring

variable {Ω : Type} [Preorder Ω] [MeasurableSpace Ω]

lemma rotor_read (hA : Dial Y c A)
    {D : Grid Ω Y.Cut} (hD : Y.ClearGrid D)
    {f : Ω → G → ℝ} (hf : Shows D A f) :
    Integrable (fun ω => scalarRotor s X P I (f ω)) D.law ∧
    rotor s X Y P I A ≤ ∫ ω, scalarRotor s X P I (f ω) ∂D.law := by
  have ib := box_integrable h.continuous hf.meas (hA.ae_box hf)
  have il := (h.loss_integrable hD hf hA.upper).const_mul v.weight
  have e := h.loss_read hD hf hA.upper
  simp only [s.lossAt_len] at il e
  refine ⟨ib.add il, ?_⟩
  unfold scalarRotor rotor Arith.Specialization.burden
  rw [integral_add ib il, integral_const_mul, ← e]
  exact add_le_add (h.debit_le hA hD hf).2 le_rfl

variable [R.Excess] [s.Good]

lemma rotor_uncross (hA : Dial Y c A) (hB : Dial Y c B) :
    rotor s X Y P I (A ⊔ B) + rotor s X Y P I (A ⊓ B) ≤
      rotor s X Y P I A + rotor s X Y P I B := by
  have hy := h.reader.neutral
  let f := scorePieces X Y P I
  have he : f (A ⊔ B) = f A ⊔ f B := funext fun _ => scorePiece_sup ..
  have he' : f (A ⊓ B) = f A ⊓ f B := funext fun _ => scorePiece_inf h.toIsSlots ..
  unfold rotor
  unfold f at he he'
  rw [he,he']
  apply h.prism.burden_uncross (h.rational_piece hy hA) (h.rational_piece hy hB)
  rw [← he]
  exact indep_scorePieces h.toIsSlots h.fits (hA.sup hB hy).upper

lemma cheap (hA : Dial Y c A) (hB : Dial Y c B) (hle : A ≤ B ∨ B ≤ A) :
    CheapChanges (rotor s X Y P I) A B := by
  intro m t u hd hu
  have h₀ := h.rotor_uncross (hA.swap hB m) (hA.swap hB t)
  rcases hle with hab|hba
  · obtain ⟨e,e'⟩ := swap_disjoint hab hd hu
    rwa [e,e'] at h₀
  · have he : swapIn A B m ⊓ swapIn A B t = swapIn A B u ∧ swapIn A B m ⊔ swapIn A B t = A :=
      swap_disjoint (L := (Score Y.Cut)ᵒᵈ) (x := A) (y := B) hba hd hu
    rwa [he.1,he.2,add_comm] at h₀

/-- Isolated-coordinate argument. It suffices to be able to read
each age on a (potentially different) clear grid with common law. -/
lemma mix (hy : Y.rank = 1) (hA : Dial Y c A)
    {μ : Measure Ω} {t : Ω → ℝ}
    (ht : ∀ᵐ ω ∂μ, t ω ∈ Set.Icc 0 1) (hm : AEMeasurable t μ)
    (hg : ∀ i, ∃ D : Grid Ω Y.Cut,
      Y.ClearGrid D ∧ D.law = μ ∧ D.Realizes (A i) (fun ω => t ω * c i)) :
    RotorMix (rotor s X Y P I) (scalarRotor s X P I) c μ t A := by
  refine ⟨ht,hm,?_⟩
  intro b hb
  have hbox : b • c ∈ Set.Icc 0 c := by
    rcases hb with rfl|rfl <;> simp [h.nonneg]
  have hB := dial_still h.reader.neutral hbox
  have hle : still (b • c) ≤ A ∨ A ≤ still (b • c) := by
    rcases hb with rfl|rfl
    · rw [zero_smul]
      exact .inl fun i => (hA.range i).1
    · rw [one_smul]
      exact .inr hA.upper
  choose D hd he hr using hg
  have hh i := h.rotor_read (hB.swap hA {i}) (hd i)
    (shows_isolated (f := fun ω => t ω • c) _ i (hr i))
  simp only [he] at hh
  exact ⟨_, h.cheap hB hA hle, by rw [h.rotor_still hbox, hy, one_mul],
    fun i => (hh i).1, fun i => (hh i).2⟩

end CostFrame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
