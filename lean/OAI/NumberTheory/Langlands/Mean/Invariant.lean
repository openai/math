module

public import OAI.NumberTheory.Langlands.MeanBasic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import OAI.NumberTheory.Langlands.MeanLimit

/-!
# Invariant means

An arbitrary commuting family of endomaps of a nonempty type
admits a mean invariant on bounded functions. In particular
this applies to translations on a commutative monoid.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Mean

open Filter Topology

variable {α ι : Type*}

private def Fixed (μ : Mean α) (p : α → α) : Prop :=
  ∀ f, HasBound f → μ (fun x ↦ f (p x)) = μ f

private lemma shift : ∃ m : Mean ℕ, Fixed m (· + 1) := by
  let v (n : ℕ) : Mean ℕ :=
    finset (Finset.range (n+1)) (fun _ ↦ (↑(n+1 : ℕ) : ℝ)⁻¹)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀]; positivity)
  let u : Ultrafilter ℕ := .of atTop
  refine ⟨lim u v, fun f hf ↦ ?_⟩
  rw [← sub_eq_zero, ← Mean.sub]
  refine tendsto_nhds_unique (tendsto_lim u v ((hf.comp (· + 1)).sub hf)) ?_
  have num := ((hf.comp (· + 1)).sub (HasBound.const (f 0))).tendsto_ultra u
  have den : Tendsto (fun n ↦ (↑(n+1 : ℕ) : ℝ)) (u : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).mono_left (Ultrafilter.of_le _))
  refine (num.div_atTop den).congr (fun n ↦ ?_)
  rw [div_eq_inv_mul, finset_apply, ← Finset.mul_sum, Finset.sum_range_sub]

private lemma extend_fixed (μ : Mean α) (p : α → α) :
    ∃ ν, Fixed ν p ∧ ∀ q, Function.Commute q p → Fixed μ q → Fixed ν q := by
  obtain ⟨m,h⟩ := shift
  let k (n : ℕ) := μ.map p^[n]
  refine ⟨m.bind k, fun f hf ↦ ?_, fun q c g f hf ↦ ?_⟩
  · rw [bind_apply, bind_apply, ← h _ (hf.mean k)]
    exact m.congr (fun n ↦ μ.congr (fun x ↦ congrArg f (Function.iterate_succ_apply' ..).symm))
  · rw [bind_apply, bind_apply]
    refine m.congr (fun n ↦ ?_)
    exact Eq.trans (μ.congr (fun x ↦ congrArg f (c.iterate_right n x))) (g _ (hf.comp _))

variable [Nonempty α]

public lemma exists_fixed (p : ι → α → α)
    (comm : ∀ i j, Function.Commute (p i) (p j)) :
    ∃ μ : Mean α, ∀ i f, HasBound f → μ (fun x ↦ f (p i x)) = μ f := by
  classical
  have finite (s : Finset ι) : ∃ ν, ∀ i ∈ s, Fixed ν (p i) := by
    induction s using Finset.induction with
    | empty => exact ⟨dirac (Classical.ofNonempty), by simp⟩
    | @insert i s _ ih =>
      obtain ⟨μ,h⟩ := ih
      obtain ⟨ν,a,b⟩ := extend_fixed μ (p i)
      refine ⟨ν, fun j w ↦ ?_⟩
      rcases Finset.mem_insert.mp w with rfl|hj
      · exact a
      · exact b _ (comm j i) (h j hj)
  choose k hk using finite
  let u : Ultrafilter (Finset ι) := .of atTop
  refine ⟨lim u k, fun i f hf ↦ ?_⟩
  refine tendsto_nhds_unique ((tendsto_lim u k (hf.comp (p i))).congr' ?_)
    (tendsto_lim u k hf)
  exact ((eventually_ge_atTop ({i} : Finset ι)).mono (fun s hs ↦
    hk s i (hs (Finset.mem_singleton_self _)) f hf)).filter_mono (Ultrafilter.of_le _)

public lemma exists_invariant (S : Type*) [AddCommMonoid S] :
    ∃ μ : Mean S, ∀ f, HasBound f → ∀ s, μ (fun t ↦ f (s + t)) = μ f := by
  obtain ⟨μ,h⟩ := exists_fixed (fun s t : S ↦ s + t) (fun i j ↦ add_left_comm i j)
  exact ⟨μ, fun f hf s ↦ h s f hf⟩

public lemma exists_mul_invariant (S : Type*) [CommMonoid S] :
    ∃ μ : Mean S, ∀ f, HasBound f → ∀ s, μ (fun t ↦ f (s * t)) = μ f := by
  obtain ⟨μ,h⟩ := exists_fixed (fun s t : S ↦ s * t) (fun i j ↦ mul_left_comm i j)
  exact ⟨μ, fun f hf s ↦ h s f hf⟩

end OAI.NumberTheory.Langlands.Mean
