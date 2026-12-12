module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Radical
import Mathlib.Data.Pi.Interval


noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Filter HahnSeries

variable {J K : Type} [Field K]

@[expose] public section

/-- Exponents are embedded; coefficients additionally loaded by
ordinary series `v`. -/
structure Load (J K : Type) [Field K] where
  stretch : (J → ℤ) →+ (J → ℤ)
  reflects (i j) : stretch i ≤ stretch j ↔ i ≤ j
  v : (J → ℤ) → Puiseux J K
  v_zero : v 0 = 1
  aground (i) : Aground (v i)

def Load.term (l : Load J K) (f : Puiseux J K) (i : J → ℤ) : Puiseux J K :=
  single (l.stretch i) (f.coeff i) * l.v i

end

namespace Load

variable (l : Load J K)

public lemma support_term {f : Puiseux J K} {i a}
    (ha : a ∈ (l.term f i).support) :
    i ∈ f.support ∧ ∃ j ∈ (l.v i).support, l.stretch i + j = a := by
  classical
  obtain ⟨x,hx,j,hj,rfl⟩ := support_mul_subset ha
  by_cases h : x = l.stretch i
  · subst x
    exact ⟨by simpa using hx, j,hj,rfl⟩
  · simp [h] at hx

public lemma stretch_le {f : Puiseux J K} {i a}
    (ha : a ∈ (l.term f i).support) : l.stretch i ≤ a := by
  obtain ⟨j,hj,rfl⟩ := (l.support_term ha).2
  exact le_add_of_nonneg_right (l.aground i j hj)

variable [Fintype J]

private def family (f : Puiseux J K) : SummableFamily (J → ℤ) K (J → ℤ) where
  toFun := l.term f
  isPWO_iUnion_support' := by
    obtain ⟨m,hm⟩ := bddBelow f
    refine (Set.IsPWO.pi (s := fun j => Set.Ici (l.stretch m j)) fun _ =>
      Set.IsWF.isPWO bddBelow_Ici.wellFoundedOn_lt).mono (Set.iUnion_subset fun i _ hi j _ => ?_)
    exact (((l.reflects ..).mpr (hm (l.support_term hi).1)).trans (l.stretch_le hi)) j
  finite_co_support' a := by
    classical
    obtain ⟨m,hm⟩ := bddBelow f
    have inj : Function.Injective l.stretch := fun _ _ h =>
      le_antisymm ((l.reflects ..).mp h.le) ((l.reflects ..).mp h.ge)
    refine ((Set.finite_Icc (l.stretch m) a).preimage inj.injOn).subset fun i hi => ?_
    change a ∈ (l.term f i).support at hi
    exact ⟨(l.reflects ..).mpr (hm (l.support_term hi).1), l.stretch_le hi⟩

public section

def run (f : Puiseux J K) : Puiseux J K :=
  (l.family f).hsum

lemma support_run {f : Puiseux J K} {a} (ha : a ∈ (l.run f).support) :
    ∃ i ∈ f.support, ∃ j ∈ (l.v i).support, l.stretch i + j = a := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
    (SummableFamily.support_hsum_subset (s := l.family f) ha)
  exact ⟨i, l.support_term (f := f) hi⟩

lemma soon (f : Puiseux J K) (a) :
    ∀ᶠ s in atTop, (∑ i ∈ s, l.term f i).coeff a = (l.run f).coeff a := by
  classical
  let t := (l.family f).finite_co_support a
  filter_upwards [eventually_ge_atTop t.toFinset] with s hs
  rw [coeff_sum]
  exact (SummableFamily.coeff_hsum_eq_sum_of_subset
    (s := l.family f) (fun _ hi => hs (t.mem_toFinset.mpr hi))).symm

lemma run_add (f g : Puiseux J K) : l.run (f + g) = l.run f + l.run g := by
  rw [run, run, run, ← SummableFamily.hsum_add]
  apply congrArg
  apply SummableFamily.ext
  intro i
  change l.term _ i = l.term f i + l.term g i
  simp [term, add_mul]

lemma run_single (i) (x : K) :
    l.run (single i x) = single (l.stretch i) x * l.v i := by
  classical
  ext a
  rw [run, SummableFamily.coeff_hsum, finsum_eq_single _ i]
  · change (l.term _ i).coeff _ = _
    simp [term]
  · intro j hj
    change (l.term _ j).coeff _ = _
    simp [term, hj]

lemma run_C (x : K) : l.run (C x) = C x := by
  simpa [C_apply, l.v_zero] using l.run_single 0 x

lemma run_zero : l.run 0 = 0 := by simpa using l.run_C 0
lemma run_one : l.run 1 = 1 := by simpa using l.run_C 1

lemma fixed {f : Puiseux J K}
    (he : ∀ i ∈ f.support, l.stretch i = i ∧ l.v i = 1) :
    l.run f = f := by
  classical
  have H (i) : l.family f i = single i (f.coeff i) := by
    change l.term f i = _
    by_cases h : f.coeff i = 0
    · simp [term, h]
    simp [term, (he i h).1, (he i h).2]
  ext a
  rw [run, SummableFamily.coeff_hsum, finsum_eq_single _ a]
  · simp [H]
  · intro i h
    simp [H, Ne.symm h]

end

public section

lemma run_mul {f g : Puiseux J K}
    (h : ∀ i ∈ f.support, ∀ j ∈ g.support, l.v (i+j) = l.v i * l.v j) :
    l.run (f*g) = l.run f * l.run g := by
  rw [run, run, run, ← SummableFamily.hsum_mul]
  apply hsum_regroup _ _ (fun p => p.1 + p.2)
    (Finset.antidiagonal f.isPWO_support g.isPWO_support)
  · exact fun _ _ h => (Finset.mem_antidiagonal.mp h).2.2
  · intro p hp
    change l.term f _ * l.term g _ ≠ 0 at hp
    refine Finset.mem_antidiagonal.mpr ⟨fun e => hp ?_, fun e => hp ?_, rfl⟩
    all_goals simp [term, e]
  · intro a
    change l.term _ _ = _
    have sm {ι : Type} (s : Finset ι) (x : ι → K) :
        single (l.stretch a) (∑ i ∈ s, x i) = ∑ i ∈ s, single (l.stretch a) (x i) :=
      map_sum (single.addMonoidHom _) _ _
    rw [term, coeff_mul, sm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h₁,h₂,eq⟩ := Finset.mem_antidiagonal.mp hp
    change _ = l.term f p.1 * l.term g p.2
    rw [← eq, map_add, h _ h₁ _ h₂, ← single_mul_single, mul_mul_mul_comm]
    rfl

open Arith Real

/-- Bill for loading. The condition expresses that each loaded scalar
factor is covered by the gain in depth plus the gain in offset. -/
lemma bill {e e' : J → ℕ+} {w : Option Nat.Primes} {σ : K →+* completedAt w}
    {h h' : J → ℝ} {m : J → ℤ} {b b' : ℝ} {f : Puiseux J K}
    (H : Bill e w σ h m b f)
    (hv : ∀ i ∈ f.support, Bill e' w σ h' 0
      ((b' - b) + depth e' h' (l.stretch i + l.stretch m) - depth e h (i + m)) (l.v i)) :
    Bill e' w σ h' (l.stretch m) b' (l.run f) := by
  classical
  apply bill_closed _ (l.soon f)
  apply Eventually.of_forall
  intro s
  let p (i : J → ℤ) := ((Real.log ‖σ (f.coeff i)‖ -
      depth e' h' (l.stretch i + l.stretch m)) +
      ((b' - b) + depth e' h' (l.stretch i + l.stretch m) - depth e h (i + m)))
  let t := s.filter fun i => i ∈ f.support
  have ts : t ⊆ s := Finset.filter_subset ..
  rw [← Finset.sum_subset ts (by
    intro i his hit
    have hi : f.coeff i = 0 := not_ne_iff.mp (fun e => hit (Finset.mem_filter.mpr ⟨his,e⟩))
    simp [term, hi])]
  have pos {i} (hi : i ∈ t) : 0 < ‖σ (f.coeff i)‖ :=
    norm_pos_iff.mpr ((map_ne_zero σ).mpr (Finset.mem_filter.mp hi).2)
  refine bill_sum (p := p) ?_ ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [term, ← add_zero (l.stretch m)]
    refine (bill_single ?_ ?_).mul (hv i hi')
    · simpa using (l.reflects ..).mpr (H.support i hi')
    · rw [sub_add_cancel, exp_log (pos hi)]
  · intro arch
    calc
      _ = (∑ i ∈ t, ‖σ (f.coeff i)‖ * exp (-depth e h (i+m))) * exp (b'-b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [show p i = (Real.log ‖σ (f.coeff i)‖ + -depth e h (i+m)) + (b'-b) by dsimp [p]; ring,
          exp_add, exp_add, exp_log (pos hi)]
      _ ≤ exp b * exp (b'-b) :=
        mul_le_mul_of_nonneg_right (H.range arch _) (exp_pos _).le
      _ = _ := by rw [← exp_add, add_sub_cancel]
  · intro _ i hi
    have hlog := (Real.log_le_iff_le_exp (pos hi)).mpr (H.norm_le i)
    dsimp [p]
    linarith only [hlog]

end
end Load
end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
