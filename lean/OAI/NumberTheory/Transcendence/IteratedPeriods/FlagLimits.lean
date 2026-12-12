module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PowerCoverGauges
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RComparison

/-!
# Convergence of filtrations by gauges

A limit flag is represented by gauges tending to the identity.
The ranks are eventually constant and membership in each limit subspace
is preserved by vector convergence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open Filter Matrix MumfordTate.Spec
open Module (finrank)
open NormedSpace (exp)
open scoped Topology Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]
  {A : Mat n}

section

variable {α β : Type*}

/-- Tending to the indicated flag via gauges tending to one. -/
def ConvergesByGauges (l : Filter α) (f : α → Fil n) (F : Fil n) : Prop :=
  ∃ g : α → Mat n, Tendsto g l (𝓝 1) ∧ ∀ᶠ t in l, f t = push (g t) F

namespace ConvergesByGauges

variable {l : Filter α} {l' : Filter β} {f f' : α → Fil n} {F F' : Fil n}

lemma congr (h : ConvergesByGauges l f F) (eq : f =ᶠ[l] f') : ConvergesByGauges l f' F := by
  obtain ⟨g,tg,e⟩ := h
  exact ⟨g,tg,(eq.and e).mono fun _ pair => pair.1.symm.trans pair.2⟩

lemma comp (h : ConvergesByGauges l f F) {a : β → α} (ta : Tendsto a l' l) :
    ConvergesByGauges l' (fun t => f (a t)) F := by
  obtain ⟨g,tg,e⟩ := h
  exact ⟨_, tg.comp ta, ta.eventually e⟩

lemma finrank_eventually (h : ConvergesByGauges l f F) :
    ∀ᶠ t in l, ∀ p, finrank ℂ (f t p) = finrank ℂ (F p) := by
  obtain ⟨g,tg,e⟩ := h
  filter_upwards [e,tg.eventually (Units.isOpen.mem_nhds isUnit_one)] with t eq u p
  rw [eq, finrank_push u]

lemma map (h : ConvergesByGauges l f F) (u : IsUnit A) :
    ConvergesByGauges l (fun t => push A (f t)) (push A F) := by
  obtain ⟨g,tg,e⟩ := h
  refine ⟨fun t => A * g t * A⁻¹, ?_, ?_⟩
  · simpa [mat_mul_inv u] using (tg.const_mul A).mul_const A⁻¹
  · filter_upwards [e] with t eq
    rw [eq, ← push_mul, ← push_mul, mul_assoc _ A⁻¹, mat_inv_mul u, mul_one]

variable {p : ℤ} {x : n → ℂ}

lemma exists_vector_tendsto (h : ConvergesByGauges l f F) (hx : x ∈ F p) :
    ∃ v : α → (n → ℂ), Tendsto v l (𝓝 x) ∧ ∀ᶠ t in l, v t ∈ f t p := by
  obtain ⟨g,tg,e⟩ := h
  refine ⟨fun t => g t *ᵥ x, by simpa using ODE.lim_mulVec tg (tendsto_const_nhds (x := x)), ?_⟩
  filter_upwards [e] with t eq
  rw [eq]; exact mulVec_mem_push _ hx

variable [l.NeBot]

lemma mem_of_tendsto (h : ConvergesByGauges l f F) {v : α → (n → ℂ)}
    (tv : Tendsto v l (𝓝 x)) (hv : ∀ᶠ t in l, v t ∈ f t p) :
    x ∈ F p := by
  obtain ⟨g,tg,e⟩ := h
  have ti := (mat_inv_analytic isUnit_one).continuousAt.tendsto.comp tg
  have tv' := ODE.lim_mulVec ti tv
  rw [inv_one, one_mulVec] at tv'
  apply (F p).closed_of_finiteDimensional.mem_of_tendsto tv'
  filter_upwards [e,tg.eventually (Units.isOpen.mem_nhds isUnit_one),hv] with t eq u h
  rwa [eq, mem_push_iff u] at h

lemma unique (h : ConvergesByGauges l f F) (h' : ConvergesByGauges l f F') : F = F' := by
  funext p
  apply le_antisymm
  · intro x hx
    obtain ⟨_,tv,hv⟩ := h.exists_vector_tendsto hx
    exact h'.mem_of_tendsto tv hv
  · intro x hx
    obtain ⟨_,tv,hv⟩ := h'.exists_vector_tendsto hx
    exact h.mem_of_tendsto tv hv

lemma lowers (h : ConvergesByGauges l f F) (low : ∀ᶠ t in l, Lowers A (f t)) : Lowers A F := by
  intro p x hx
  obtain ⟨_,tv,hv⟩ := h.exists_vector_tendsto hx
  apply h.mem_of_tendsto (ODE.lim_mulVec tendsto_const_nhds tv)
  filter_upwards [low,hv] with t ht hv
  exact ht p _ hv

end ConvergesByGauges

end

variable {W F : Fil n} {f : ℂ → Fil n}

open scoped Matrix.Norms.Elementwise in
lemma HasLimitHodgeFiltration.convergesByGauges {d : ℕ} (h : HasLimitHodgeFiltration A W f d F) (hd : 0 < d) :
    ConvergesByGauges (comap Complex.im atTop) (fun z => push (exp (-z • A)) (f z)) F := by
  obtain ⟨g,hg,zero,_,eq⟩ := h
  refine ⟨fun z => g (qCover d z),
    zero ▸ hg.continuousAt.tendsto.comp (tendsto_qCover hd), ?_⟩
  filter_upwards [eq] with z hz
  rw [show f z = push _ F from funext hz, ← push_mul, neg_smul, Matrix.exp_neg,
    ← mul_assoc, mat_inv_mul (Matrix.isUnit_exp _), one_mul]

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
