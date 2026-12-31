module

public import Mathlib.Order.Interval.Finset.Fin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Mean
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Play
public import OAI.NumberTheory.Langlands.Defect
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Panel.PanelBundle
import OAI.Analysis.Langlands.Growth.Tropical

/-! # Packet interface -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

structure Scale where
  R : ℝ
  N : ℕ
  M : ℕ
  ε : ℝ
  g : ℝ
  large : 2^60 ≤ R
  count : 0 < N
  batches : 0 < M
  num : N ≤ R
  cap : M ≤ R
  inv : (N:ℝ)⁻¹ ≤ ε
  slack : 2^60 * ε ≤ g
  unit : g ≤ 1

instance (p : Scale) : NeZero p.N := ⟨p.count.ne'⟩
instance (p : Scale) : NeZero p.M := ⟨p.batches.ne'⟩

namespace Scale

variable (p : Scale)

/-- Fineness. -/
abbrev η := (p.R^1200)⁻¹

/-- Layout error tolerance. -/
abbrev err := p.η ^ 4

abbrev e (n : ℕ) := (p.R^n)⁻¹
abbrev b := p.R^12
abbrev price := p.R^200
abbrev δ := p.η^2

theorem pos : 0 < p.R := lt_of_lt_of_le (by norm_num) p.large
theorem pos_e (n) : 0 < p.e n := inv_pos.mpr (pow_pos p.pos _)
theorem bp : 0 < p.b := pow_pos p.pos _
theorem price_pos : 0 < p.price := pow_pos p.pos _
theorem ηp : 0 < p.η := p.pos_e _
theorem η_le : p.η ≤ 1 := by tropical [p.large]
theorem δnn : 0 ≤ p.δ := sq_nonneg _

theorem n : (1:ℝ) ≤ p.N := by exact_mod_cast p.count
theorem m : (1:ℝ) ≤ p.M := by exact_mod_cast p.batches
theorem eps : p.R⁻¹ ≤ p.ε :=
  (inv_anti₀ (by linarith [p.n]) p.num).trans p.inv
theorem ep : 0 < p.ε := lt_of_lt_of_le (inv_pos.mpr p.pos) p.eps
theorem gp : 0 < p.g := by tropical [p.slack, p.ep]

end Scale

open scoped Ac
variable {C : Ac.{0}} [Abel C]

structure Row (X : C) (Λ : Type) where
  idx : Type
  [finite : Fintype idx]
  label : idx → Λ
  lay : Layout X idx

attribute [instance] Row.finite

variable [Measured C] {X : C} {I J Λ : Type}

/-- Batches certified by erasure intersection bounds (`E` tests vs.
`F` batches). Low uses `Cover`, high uses `Many`. -/
structure Partners (E : Layout X I) (s : Set I) (F : Layout X J) (t : Set J)
    (e : ℝ) : Prop where
  left : rk (E.pack.push (E.split.part s) ⊓ F.pack.push (F.split.part tᶜ)) ≤ e
  right : rk (F.pack.push (F.split.part t) ⊓ E.pack.push (E.split.part sᶜ)) ≤ e

def Cover (p : Scale) (E : Layout X I) (s : Set I) (F : Layout X J) : Prop :=
  ∃ f : J → Fin p.M, ∀ k, Partners E s F (f ⁻¹' {k}) p.err

def Many (p : Scale) (E : Layout X I) (s : Set I) (F : Layout X J) : Prop :=
  ∃ (n : ℕ) (t : Fin n → Set J), 1 ≤ 2^24 / p.M * (n : ℝ) ∧
    Pairwise (Function.onFun Disjoint t) ∧ ∀ k, Partners E s F (t k) p.err

def dull (m : Marks Λ) (l h : Row X Λ) : Set (l.idx × h.idx) :=
  {e | ¬ m.quiet (l.label e.1) (h.label e.2)}

structure Packet (p : Scale) (m : Marks Λ) (X : C) where
  low : Fin p.N → Row X Λ
  high : Fin p.N → Row X Λ
  edge : ∀ j i, Layout X ((low j).idx × (high i).idx)
  test : ∀ i, Set ((low i).idx × (high i).idx)
  low_ok j : (low j).lay.defect (len C) ≤ p.err
  high_ok i : (high i).lay.defect (len C) ≤ p.err
  edge_ok j i : (edge j i).defect (len C) ≤ p.err
  left j i : (edge j i).Refines (len C) (low j).lay Prod.fst p.err
  right j i : (edge j i).Refines (len C) (high i).lay Prod.snd p.err
  cover i : ∃ j, Cover p (edge i i) (test i) (edge i j)
  many i : ∃ j, Many p (edge i i) (test i) (edge j i)

  test_size i : rk ((edge i i).split.part (test i)) ≤ 2 / p.M
  flash i e : e ∈ test i → 0 < rk ((edge i i).split.block e) →
    m.flash ((low i).label e.1) ((high i).label e.2)
  dull_avg i :
    avg (Finset.Iio i) (fun j => rk ((edge j i).split.part (dull m (low j) (high i)))) ≤ p.ε ^ 2

/-- Geometry conclusion. -/
def Clash : Prop :=
  ∀ (p : Scale) {Λ Ω : Type} [Finite Ω] [Nonempty Ω] (m : Marks Λ)
    (w : Play Ω Λ) {ρ : ℝ}, w.Ready m p.ε p.g ρ →
    ∀ (P : Panel.Normal (Ω × Book.Pad Ω) ρ), Packet p m P.X → False
