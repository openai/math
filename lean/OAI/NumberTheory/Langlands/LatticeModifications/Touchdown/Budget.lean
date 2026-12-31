module

import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Absolute width budget on a lane

The syntactic supply reserves a growing (`Spare`) number of batches.
Here we also budget the absolute width of the *union* of factors used.

For a unary lane (`shape` singleton), a nominal step costs the factorial
mesh and a dust token costs one (corresponding to width minus one).
Thus the budget is for the sum of absolute nominal widths, **not**
absolute value after cancellation. The little-o condition is unchanged
if a unit negative step costs an amount bounded above and below by
positive constants (e.g. for a realization including positive companions);
or if there's bounded *total* further cost, e.g. from the zero-width
marker tokens.

Technical lemmas generic. This is an optional policy on usages; in
particular, it does *not* remove other constraints (roles, batch buffers,
etc.).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Touchdown

open Supply Filter

def cost (t : Token) : ℝ :=
  match t.kind with
  | .step .. => mesh t.addr.n
  | .dust .. => 1
  | .mark .. => 0

def fee (A : Tokens) : ℝ := ∑ t ∈ A, cost t

/-- Budget capacity for a lane in the trimmed presentation. -/
def pot (l : Lane) : ℝ := (l.n : ℝ)^2

variable {I : Type}
open scoped Topology

structure Budget (U : UFrame I) (l : I → Lane) (A : I → Tokens) : Prop where
  lane : ∀ᶠ i in U.f, A i ⊆ (l i).tokens
  cheap : Tendsto (fun i => fee (A i) / pot (l i)) U.f (𝓝 0)

theorem cost_nonneg (t : Token) : 0 ≤ cost t := by
  unfold cost
  split
  · exact Rat.cast_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact zero_le_one
  · exact le_rfl

theorem fee_nonneg (A) : 0 ≤ fee A :=
  Finset.sum_nonneg fun _ _ => cost_nonneg _

theorem fee_mono {A B} (h : A ⊆ B) : fee A ≤ fee B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => cost_nonneg _

theorem fee_union (A B) : fee (A ∪ B) ≤ fee A + fee B :=
  (le_add_of_nonneg_right (fee_nonneg (A ∩ B))).trans
    (le_of_eq Finset.sum_union_inter)

theorem pot_nonneg (l) : 0 ≤ pot l := sq_nonneg _

variable {U : UFrame I} {l : I → Lane} {A B : I → Tokens}

theorem Budget.empty (U : UFrame I) (l) : Budget U l (fun _ => ∅) where
  lane := .of_forall fun _ => Finset.empty_subset _
  cheap := by
    simp only [fee, Finset.sum_empty, zero_div]
    exact tendsto_const_nhds

theorem Budget.mono (b : Budget U l B) (h : ∀ᶠ i in U.f, A i ⊆ B i) :
    Budget U l A where
  lane := (h.and b.lane).mono fun _ ⟨x,y⟩ => x.trans y
  cheap := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds b.cheap (.of_forall fun _ => div_nonneg (fee_nonneg _) (pot_nonneg _))
    (h.mono fun _ x => div_le_div_of_nonneg_right (fee_mono x) (pot_nonneg _))

theorem Budget.union (a : Budget U l A) (b : Budget U l B) :
    Budget U l (fun i => A i ∪ B i) where
  lane := (a.lane.and b.lane).mono fun _ ⟨x,y⟩ => Finset.union_subset x y
  cheap := by
    have t := a.cheap.add b.cheap
    rw [add_zero] at t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun _ => div_nonneg (fee_nonneg _) (pot_nonneg _))
    intro i
    dsimp only
    rw [← add_div]
    exact div_le_div_of_nonneg_right (fee_union ..) (pot_nonneg _)

theorem pot_grows (h : Growing U l) : Tendsto (fun i => pot (l i)) U.f atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp h)

/-- Transfer budget between alternative nonnegative absolute width conventions. -/
theorem cheaper (h : Growing U l) {f g : I → ℝ} {c d : ℝ}
    (t : Tendsto (fun i => g i / pot (l i)) U.f (𝓝 0))
    (p : ∀ᶠ i in U.f, 0 ≤ f i ∧ f i ≤ c * g i + d) :
    Tendsto (fun i => f i / pot (l i)) U.f (𝓝 0) := by
  have t := (t.const_mul c).add ((pot_grows h).const_div_atTop d)
  rw [mul_zero, add_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (p.mono fun _ h => div_nonneg h.1 (pot_nonneg _))
  filter_upwards [p] with i h
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h.2 (pot_nonneg _)

theorem budget_iff (h : Growing U l) (k : ∀ᶠ i in U.f, A i ⊆ (l i).tokens)
    {f : I → ℝ} {c c' d d' : ℝ}
    (p : ∀ᶠ i in U.f, 0 ≤ f i ∧ f i ≤ c * fee (A i) + d ∧ fee (A i) ≤ c' * f i + d') :
    Budget U l A ↔ Tendsto (fun i => f i / pot (l i)) U.f (𝓝 0) :=
  ⟨fun a => cheaper h a.cheap (p.mono fun _ x => ⟨x.1,x.2.1⟩),
    fun t => ⟨k,cheaper h t (p.mono fun _ x => ⟨fee_nonneg _, x.2.2⟩)⟩⟩

theorem Budget.countable_cover (h : Growing U l) (W : ℕ → I → Tokens)
    (w : ∀ k, Budget U l (W k)) :
    ∃ C, Budget U l C ∧ ∀ k, ∀ᶠ i in U.f, W k i ⊆ C i := by
  have : U.CI := ⟨_,h⟩
  let X k i := (Finset.range k).biUnion fun j => W j i
  have x k : Budget U l (X k) := by
    induction k with
    | zero =>
      simpa [X] using Budget.empty U l
    | succ k ih =>
      simpa [X, Finset.range_add_one] using (w k).union ih
  have e k : ∀ᶠ i in U.f, X k i ⊆ (l i).tokens ∧
      fee (X k i) / pot (l i) ≤ (1:ℝ)/((k:ℝ)+1) :=
    (x k).lane.and ((x k).cheap.eventually (ge_mem_nhds (by positivity)))
  obtain ⟨n,t,d⟩ := U.diagonal e
  refine ⟨fun i => X (n i) i, ⟨d.mono fun _ h => (h _ le_rfl).1,?_⟩,fun k => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_atTop_add_const_right _ (1:ℝ)
        (tendsto_natCast_atTop_atTop.comp t)).const_div_atTop 1)
      (.of_forall fun _ => div_nonneg (fee_nonneg _) (pot_nonneg _))
      (d.mono fun _ h => (h _ le_rfl).2)
  · exact (t.eventually (eventually_gt_atTop k)).mono fun _ h _ q =>
      Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr h, q⟩

theorem Budget.usage_cover {K : I → Kit} (g : Inflating U K) (h : Growing U l)
    {F : Face} {r : I → Set ℕ} {W : ℕ → I → Tokens}
    (w : ∀ k, Budget U l (W k)) (a : ∀ k, Usage U K F r (W k)) :
    ∃ C, Budget U l C ∧ Usage U K F r C ∧ ∀ k, ∀ᶠ i in U.f, W k i ⊆ C i := by
  obtain ⟨X,p,e⟩ := Budget.countable_cover h _ w
  obtain ⟨Y,q,d⟩ := g.usage_cover a
  exact ⟨fun i => X i ∩ Y i, p.mono (.of_forall fun _ => Finset.inter_subset_left),
    q.mono (.of_forall fun _ => Finset.inter_subset_right),
    fun k => ((e k).and (d k)).mono fun _ t => Finset.subset_inter t.1 t.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Touchdown
