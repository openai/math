module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

/-! # Plaque split

Finite sector toggles of two fees. The needed pressure hypothesis
is tested only on singleton-vs-complement cuts. This suffices because
each complementary piece contains all other singleton pieces. -/

@[expose] public section

noncomputable section
open Filter Set Topology
open scoped Classical

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

variable {S M Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
variable {D : Duty S M Λ} {Ω c : M} {f g : S → ℝ} (law : D.Law)

variable {ι : Type*}

/-- Use (lower) fee `f` on sectors in A, higher fee elsewhere. -/
def toggle (f g : S → ℝ) (label : S → ι) (A : Set ι) (s : S) : ℝ :=
  if label s ∈ A then f s else g s

lemma flat_toggle (hf : Flat f) (hg : Flat g) (l : S → ι) (A : Set ι) :
    Flat (toggle f g l A) :=
  hf.pick hg fun _ ↦ by unfold toggle; split <;> simp

@[simp] lemma toggle_univ (f g : S → ℝ) (l : S → ι) : toggle f g l univ = f := by
  funext s
  simp [toggle]

@[simp] lemma toggle_empty (f g : S → ℝ) (l : S → ι) : toggle f g l ∅ = g := by
  funext s
  simp [toggle]

def Splits (D : Duty S M Λ) (f g : S → ℝ) (label : S → ι) : Prop :=
  ∀ i, rk (D.pay f) + rk (D.pay g) ≤
    rk (D.pay (toggle f g label {i})) + rk (D.pay (toggle f g label {i}ᶜ))

include law

variable (hf : Flat f) (hg : Flat g) (fg : f ≤ g) (l : S → ι)
include hf hg fg

lemma Law.toggle_inter (A B : Set ι) :
    D.pay (toggle f g l (A ∩ B)) = D.pay (toggle f g l A) ⊓ D.pay (toggle f g l B) := by
  rw [← law.high (flat_toggle hf hg l A) (flat_toggle hf hg l B)]
  congr 1
  funext s
  have h := fg s
  by_cases a : l s ∈ A <;> by_cases b : l s ∈ B <;> simp [a,b,toggle,h]

lemma Law.toggle_mono {A B : Set ι} (le : A ⊆ B) :
    D.pay (toggle f g l A) ≤ D.pay (toggle f g l B) := by
  rw [← inf_eq_left, ← law.toggle_inter hf hg fg, inter_eq_left.mpr le]

lemma Law.toggle_le (A : Set ι) :
    D.pay (toggle f g l A) ≤ D.pay f := by
  simpa using law.toggle_mono hf hg fg l (subset_univ A)

variable {l}

lemma Splits.binary (spl : D.Splits f g l) (i : ι) :
    D.pay (toggle f g l {i}) ⊔ D.pay (toggle f g l {i}ᶜ) = D.pay f := by
  apply eq_of_le_of_rk_ge (sup_le (law.toggle_le hf hg fg ..) (law.toggle_le hf hg fg ..))
  have h := spl i
  rwa [← rk_sup_add_rk_inf (D.pay (toggle f g l {i})),
    ← law.toggle_inter hf hg fg, inter_compl_self, toggle_empty,
    add_le_add_iff_right] at h

lemma Splits.le [Finite ι] [Nonempty ι] (spl : D.Splits f g l) {P}
    (h : ∀ i, D.pay (toggle f g l {i}) ≤ P) :
    D.pay f ≤ P := by
  suffices ∀ A : Set ι, D.pay (toggle f g l A) ≤ P by simpa using this univ
  intro A
  induction A, A.toFinite using Set.Finite.induction_on with
  | empty =>
    inhabit ι
    exact (law.toggle_mono hf hg fg l (empty_subset _)).trans (h default)
  | @insert i A hi _ ih =>
    have m := law.toggle_mono hf hg fg l (show {i} ⊆ insert i A from by simp)
    have r := sup_inf_assoc_of_le (D.pay (toggle f g l {i}ᶜ)) m
    rw [spl.binary law hf hg fg i, inf_eq_right.mpr (law.toggle_le hf hg fg ..),
      ← law.toggle_inter hf hg fg, show {i}ᶜ ∩ insert i A = A from by grind] at r
    rw [r]
    exact sup_le (h i) ih

end OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
