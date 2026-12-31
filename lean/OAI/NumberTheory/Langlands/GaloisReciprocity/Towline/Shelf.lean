module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Drift
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Combine trials to sweep a shell
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Towline

open Real Filter Finset WeightMonodromy.LT.CP WeightMonodromy.Incidence.Packets
open Height
open Propagation (Trial)
open FinPlace (ratEquiv)

/-- Availability of a finite family of trials covering a shell. -/
@[expose] public def Shelf (w : FinPlace ℚ → ℝ) (I : Type) : Prop :=
  ∃ S : Finset Nat.Primes, ∃ B ≥ (1:ℝ), ∃ C ≥ (1:ℝ),
    ∀ᶠ T in atTop, ∀ W ≥ T, ∃ d : I → Trial,
      (∀ i, Setup S B T W (d i)) ∧
      ∀ p : FinPlace ℚ, T ≤ log p.q →
        (w p ≤ exp (edge T W) → ∀ i, (d i).Small p.p) ∧
        (w p ∈ Set.Icc (exp W) (exp (W+1)) → ∃ i, (d i).Spike C p.p)

private def pull (X : Finset Nat.Primes) :=
  X.map ratEquiv.symm.toEmbedding

private lemma fee (X) : mass (pull X) = Propagation.mass X := by
  simp [mass, Propagation.mass, pull, weight, Propagation.weight]

private lemma mem {X p} : p ∈ pull X ↔ p.p ∈ X := by
  simp [pull]

variable {I : Type} {u : Finset (FinPlace ℚ)}

private lemma together [Fintype I] {A : ℝ} (X : I → Finset (FinPlace ℚ))
    (s : ∀ i, mass (X i) ≤ A)
    (h : ∀ p ∈ u, ∃ i, p ∈ X i) : mass u ≤ Fintype.card I * A := by
  rcases isEmpty_or_nonempty I with emp|ne
  · have e : u = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using h)
    simp [mass, e]
  classical
  choose! f hf using h
  let b i := u.filter fun p => f p = i
  have eq : ∑ i, mass (b i) = mass u :=
    sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  rw [← eq]
  refine (sum_le_card_nsmul _ _ A ?_).trans (by simp)
  intro i _
  have sub : b i ⊆ X i := fun p hp => by
    obtain ⟨mem,e⟩ := mem_filter.mp hp
    exact e ▸ hf p mem
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => ?_) (s i)
  exact div_nonneg (log_nonneg (by exact_mod_cast p.one_lt_q.le)) (by positivity)

public theorem sweep (hp : Propagation.Claim) [Finite I] {w} (h : Shelf w I) : Sweep w := by
  intro N
  obtain ⟨S,B,b,C,c,avail⟩ := h
  obtain ⟨g,hg,gain⟩ := drift hp S b c N
  let := Fintype.ofFinite I
  have a := half_pos hg
  have top := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop a)
  refine ⟨g/2,a,?_⟩
  filter_upwards [avail,gain,top.eventually (eventually_ge_atTop (Fintype.card I : ℝ))]
    with T get earn cost W wt up quiet u strike
  obtain ⟨d,s,both⟩ := get W wt
  refine (together (A := exp (-g*T)) (fun i => pull ((d i).spikes C)) ?_ ?_).trans ?_
  · intro i
    rw [fee]
    apply earn W wt up _ (s i)
    rw [← fee]
    have test p (hp : p ∈ pull (d i).failures) :
        log p.q ∈ Set.Icc T (T+1) ∧ ¬ (d i).Small p.p := by
      rw [mem, Trial.mem_failures, (s i).t, add_sub_cancel_right] at hp
      rwa [p.q_rat]
    apply quiet _ (fun p h => (test p h).1)
    intro p h
    have t := test p h
    exact le_of_not_gt fun small => t.2 ((both p t.1.1).1 small.le i)
  · intro p h
    obtain ⟨time,height⟩ := strike p h
    obtain ⟨i,e⟩ := (both p ((le_add_of_nonneg_right zero_le_one).trans time.1)).2 height
    refine ⟨i,?_⟩
    rw [mem, Trial.mem_spikes, (s i).t, (s i).width, ← p.q_rat]
    exact ⟨time,e⟩
  · apply (mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans
    rw [Function.comp_apply,id_eq,← exp_add]
    exact le_of_eq (by congr 1; ring)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Towline
