module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Test
public import OAI.NumberTheory.ShaFiniteness.Tensor.Center

/-!
# Density of test evaluations, also on renumbering
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Set hiding pair_comm

variable (s : Site w B) {A D : Set ℕ} {e : ℕ ↪ ℕ}

lemma fixed_samples (he : EqOn e id A)
    (c : V → Chamber) (hc : ∀ v, (c v).On A) :
    ∃ q : ℕ → Query V,
      Tendsto (fun n => s.meter.eval ∘ readdr e (question (q n))) atTop
      (𝓝 (s.meter.eval ∘ c)) := by
  choose Q lim using fun v => Chamber.sample_approx s.meter e (c v)
  refine ⟨fun n v => Q v n, tendsto_pi_nhds.mpr fun v => ?_⟩
  have h := lim v
  rw [(hc v).rename_eq he] at h
  exact h

lemma term_approx (he : EqOn e id A)
    {x : s.X} (hx : s.Term A x) : x ∈ closure (range (Test.eval s e)) := by
  induction hx with
  | atom c hc =>
    obtain ⟨q, lim⟩ := fixed_samples s he c hc
    refine isClosed_closure.mem_of_tendsto ((s.price_continuous.tendsto _).comp lim)
      (.of_forall fun n => subset_closure ⟨.atom (q n), ?_⟩)
    rw [Test.eval]; rfl
  | zero => exact subset_closure ⟨.zero, by rw [Test.eval]⟩
  | shift _ a ih =>
    refine map_mem_closure₂ continuous_shift ih (Rat.denseRange_cast a) ?_
    rintro _ ⟨x, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨.lift x q, by rw [Test.eval]⟩
  | dil _ a ih =>
    refine map_mem_closure₂ continuous_dil (Rat.denseRange_cast a) ih ?_
    rintro _ ⟨q, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨.stretch x q, by rw [Test.eval]⟩
  | sup _ _ ih ik =>
    refine map_mem_closure₂ continuous_sup ih ik ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨.join x y, by rw [Test.eval]⟩
  | inf _ _ ih ik =>
    refine map_mem_closure₂ continuous_inf ih ik ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨.meet x y, by rw [Test.eval]⟩

omit [FlagTheory.{1}] in
lemma embedding_fix (ha : A.Finite) (hd : D.Finite) (h : Disjoint A D) :
    ∃ e : ℕ ↪ ℕ, EqOn e id A ∧ D ⊆ (range e)ᶜ := by
  classical
  obtain ⟨f, hf⟩ := embedding_into (ha.union hd).infinite_compl
  let g i := if i ∈ A then i else f i
  have inj : Function.Injective g := by
    intro i j eq
    unfold g at eq
    split at eq <;> split at eq
    · exact eq
    · subst i
      exact (hf ⟨j, rfl⟩ (Or.inl ‹_›)).elim
    · subst j
      exact (hf ⟨i, rfl⟩ (Or.inl ‹_›)).elim
    · exact f.injective eq
  refine ⟨⟨g, inj⟩, fun i hi => ite_eq_left hi, ?_⟩
  rintro _ hj ⟨i, rfl⟩
  change g i ∈ D at hj
  unfold g at hj
  split at hj
  · exact disjoint_left.mp h ‹_› hj
  · exact hf ⟨i, rfl⟩ (Or.inr hj)

end OAI.NumberTheory.ShaFiniteness.Tensor
