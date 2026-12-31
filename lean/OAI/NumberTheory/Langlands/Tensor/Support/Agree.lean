module

public import OAI.NumberTheory.Langlands.Tensor.Support.Measurable

/-! Exact agreement; restricting to subfamilies of tests. -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

variable {ι κ Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
  {T : Tests ι} (P : Model T Ω) (R : Model T V)

/-- The second model has finite expectations of all measurements and the means agree.
(The first model in the application already has continuous distributions.) -/
def Agrees : Prop :=
  (∀ q, Integrable (fun ω => observe T q (R.sample ω)) R.law) ∧ P.mean = R.mean

def Tests.reindex (T : Tests ι) (i : κ → ι) : Tests κ := ⟨T.lo ∘ i, T.hi ∘ i⟩

def Model.reindex (i : κ → ι) : Model (T.reindex i) Ω where
  law := P.law
  prob := P.prob
  sample ω j := P.sample ω (i j)
  meas j := P.meas (i j)

lemma Agrees.reindex {P : Model T Ω} {R : Model T V} (h : Agrees P R) (i : κ → ι) :
    Agrees (P.reindex i) (R.reindex i) :=
  ⟨fun q => h.1 ⟨q.n, i ∘ q.list, q.keep, q.shape⟩,
    funext fun q => congrFun h.2 ⟨q.n, i ∘ q.list, q.keep, q.shape⟩⟩

variable [TopologicalSpace Ω]

lemma Model.continuous_reindex (hc : Continuous P.sample) (i : κ → ι) :
    Continuous (P.reindex i).sample :=
  continuous_pi fun j => (continuous_apply (i j)).comp hc

lemma Model.continuous_reindex_read (hc : Continuous P.read) (i : κ → ι) :
    Continuous (P.reindex i).read :=
  continuous_pi fun j => (continuous_apply (i j)).comp hc

variable [CompactSpace Ω]

lemma Model.capped_cont [Finite ι] (hc : Continuous P.sample) :
    ∃ B, 0 < B ∧ P.capped B := by
  choose c _ h using (fun i => compact_bound (P.continuous_mass hc i))
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 b, by positivity, .of_forall fun ω i => ?_⟩
  exact ((le_abs_self _).trans (h i ω)).trans
    ((hb (Set.mem_range_self i)).trans (le_max_right ..))

/-- Integrability in Agrees is automatic for models with continuous distributions. -/
lemma Model.int_cont (hc : Continuous P.sample) (q : Measurement ι) :
    Integrable (fun ω => observe T q (P.sample ω)) P.law := by
  obtain ⟨B, _, h⟩ := Model.capped_cont _ (P.continuous_reindex hc q.list)
  exact Model.integrableObserve _ h ⟨q.n, id, q.keep, q.shape⟩

end OAI.NumberTheory.Langlands.Tensor.Support
