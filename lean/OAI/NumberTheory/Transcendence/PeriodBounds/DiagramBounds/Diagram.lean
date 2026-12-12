module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiagramProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Pattern
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.GeneratorRank

/-!
# K diagrams

*Arithmetic estimates* §10.1. Arithmetic instructions on one diagram: pairing a
product of sources with a pattern taking an arithmetic residue,
and specifying an arithmetic measurement. No field-of-definition
condition in the theorem (packets allow extension).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena
open scoped Alphabet

variable [Digit]

namespace HodgeBounds
variable {B : Type} (I : B → Type) (R : B → ℕ → Type)

/-- Sample computation from a product. -/
structure SampleProduct (Y : Type) [AddCommGroup Y] where
  src : Sources I R
  pat : DigitWindows.Pattern src.Z Y

/-- Diagram, at a given k. -/
structure Diagram where
  β : ℝ
  Y : Type
  [grp : AddCommGroup Y]
  [alpha : Alphabet Y]
  plate : SampleProduct I R Y
  Out : Type
  [group : AddCommGroup Out]
  [alphabet : Alphabet Out]
  measure : DigitWindows.Pattern Y Out

attribute [instance] Diagram.grp Diagram.alpha Diagram.group Diagram.alphabet

variable {I R}

structure Sources.Fits (N : ℕ) (k : ℝ) (s : Sources I R) : Prop extends s.Small N k where
  rank (j : s.J) : AddGroup.rank (s.X j) ≤ N

theorem Sources.Fits.mono {N M : ℕ} {k : ℝ} {s : Sources I R}
    (h : s.Fits N k) (hk : 1 ≤ k) (hl : N ≤ M) : s.Fits M k :=
  ⟨h.toSmall.mono hk hl, fun j => (h.rank j).trans hl⟩

variable {Y : Type} [AddCommGroup Y] {A : Arena}

def SampleProduct.sample (p : SampleProduct I R Y) (T : ℝ) (song : BlockStates I R A) : A Y :=
  p.pat.eval (p.src.emit T song)

def Diagram.sample (d : Diagram I R) (T : ℝ) (song : BlockStates I R A) : A d.Y :=
  d.plate.sample T song

def Diagram.cost (d : Diagram I R) (k : ℝ) (y : A d.Y) : ℝ :=
  A.length (d.measure.eval y) / Real.log k

end HodgeBounds

namespace CyclicCoordinates

-- Adapted rank_prod
lemma rank_pi {ι : Type} [Fintype ι] (X : ι → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)] :
    AddGroup.rank (∀ i, X i) = ∑ i, AddGroup.rank (X i) := by
  apply (pow_right_strictMono₀ Digit.prime.one_lt).injective
  dsimp only
  rw [← Finset.prod_pow_eq_pow_sum]
  simp only [← tors_card]
  rw [← Nat.card_pi]
  apply Nat.card_congr
  let p := Digit.val
  exact {
    toFun := fun x i => ⟨x.val i, congrFun (show p • x.val = 0 from x.property) i⟩
    invFun := fun x => ⟨fun i => (x i).val, by
      change p • (fun i => (x i).val) = 0
      exact funext fun i => (x i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
end CyclicCoordinates

section
variable {X Q K : Type} [AddCommGroup X] [Alphabet X]
  [AddCommGroup Q] [Alphabet Q] [AddCommGroup K] [Alphabet K]
  {e : X ≃ Q × K}

omit [Alphabet K] in
lemma CyclicCoordinates.rank_quot (g : GoodChart e) : AddGroup.rank Q ≤ AddGroup.rank X :=
  AddGroup.rank_le_of_surjective _ g.surjective

omit [Alphabet Q] in
lemma CyclicCoordinates.rank_ker (g : GoodChart e) : AddGroup.rank K ≤ AddGroup.rank X :=
  CyclicCoordinates.rank_le _ g.injective

lemma DigitWindows.Pattern.rank_le (p : Pattern X Q) : AddGroup.rank Q ≤ AddGroup.rank X :=
  (CyclicCoordinates.rank_quot p.good_right).trans (CyclicCoordinates.rank_ker p.good_left)

omit [Alphabet X] in
lemma DigitWindows.Pattern.width_le (p : Pattern X Q) : width Q ≤ width X := by
  rw [width_congr p.left, width_prod, width_congr p.right, width_prod]
  exact (le_add_of_nonneg_right (width_nonneg p.R)).trans
    (le_add_of_nonneg_left (width_nonneg p.L))
end

namespace HodgeBounds.Sources
variable {B : Type} {I : B → Type} {R : B → ℕ → Type}
  {s : Sources I R} {N : ℕ} {k : ℝ}

lemma Fits.rank_le (h : s.Fits N k) : AddGroup.rank s.Z ≤ N*N := by
  let := Fintype.ofFinite s.J
  rw [CyclicCoordinates.rank_pi]
  calc
    _ ≤ ∑ _ : s.J, N := Finset.sum_le_sum fun j _ => h.rank j
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right N h.card

lemma Fits.width_le (h : s.Fits N k) (hk : 1 ≤ k) :
    width s.Z ≤ N*N * Real.log k := by
  let := Fintype.ofFinite s.J
  rw [width_fiber_pi]
  calc
    _ ≤ ∑ _ : s.J, N * Real.log k := Finset.sum_le_sum fun j _ => h.width j
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.card_eq_fintype_card (α := s.J)) ▸ h.card))
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hk))

end HodgeBounds.Sources
end OAI.NumberTheory.Transcendence.PeriodBounds
