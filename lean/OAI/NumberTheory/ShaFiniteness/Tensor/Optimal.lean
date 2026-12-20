module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Exposure
public import OAI.NumberTheory.ShaFiniteness.Tensor.Lex
public import OAI.NumberTheory.ShaFiniteness.Ops.Space
public import Mathlib.Analysis.Convex.Jensen

/-!
# Choice of site for tensorization

First select the exposed face of models; by concavity it contains
all comparison outputs starting from its members. Compactness lets
us maximize a further countable list of (continuous) scores over
this face, lexicographically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

def Before (x y : ℕ → ℝ) : Prop :=
  ∀ n, (∀ k < n, x k = y k) → x n ≤ y n

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

/-- Site that admits twists going only lexicographically down. -/
structure Optimal (score : Site w B → ℕ → ℝ) (s : Site w B) : Prop where
  main (e : ℕ ↪ ℕ) (d : V → Chamber) (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    let l := s.atom d
    ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), f.Main e d
  auxiliary (e : ℕ ↪ ℕ) (x : s.X) (hx : s.Term (Set.range e)ᶜ x) (r : ℝ) :
    let l := s.aux x
    ∃ t, (∀ i, Before (score (t i)) (score s)) ∧
      ∃ f : Comparison s t l (cut l r), f.Auxiliary e x

private lemma comparison_fee {s : Site w B} {t l H}
    (f : Comparison s t l H) {k} (hk : IsFee k) :
    ∑ i, f.wt i * k (t i).budget ≤ k s.budget := by
  apply le_trans (hk.concave.le_map_sum (p := fun i => (t i).budget)
      (fun i _ => (f.pos i).le) f.sum_one (by simp))
  refine hk.mono fun b => ?_
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using f.budget b

private lemma transfer_fee {s} {t : Site w B} (f : Transfer ultra s t) {k} (hk : IsFee k)
    {a : ℕ → ℝ} {c} (lim : Tendsto a ultra (𝓝 c)) (h : ∀ᶠ i in ultra, k (s i).budget ≤ a i) :
    k t.budget ≤ c := by
  have e : Tendsto (fun i => (s i).budget ⊓ t.budget) ultra (𝓝 t.budget) := by
    refine tendsto_pi_nhds.mpr fun b => tendsto_order.mpr ⟨?_, ?_⟩
    · intro x hx
      filter_upwards [f.budget b ((t.budget b - x) / 2) (by linarith)] with i hi
      exact lt_min (show x < (s i).budget b from by linarith) hx
    · exact fun x hx => Eventually.of_forall fun i => inf_lt_of_right_lt hx
  apply le_of_tendsto_of_tendsto ((hk.cont.tendsto _).comp e) lim
  exact h.mono (fun _ hi => (hk.mono inf_le_left).trans hi)

variable {M : Type*} {s : M → Site w B} {g : ℕ → (B → ℝ) → ℝ}

namespace Exposure
variable {need : Set B} (E : Exposure (fun m => (s m).budget) g need)

def face : Set M := {m | ∀ n, E.K n (s m).budget ≤ E.goal}

lemma comparison {m} (hm : m ∈ E.face) {v l H}
    (f : Comparison (s m) (s ∘ v) l H) (i) : v i ∈ E.face := by
  intro k
  suffices f.wt i * (E.K k (s (v i)).budget - E.goal) ≤ E.goal - E.goal by
    by_contra! bad
    linarith [mul_pos (f.pos i) (sub_pos.mpr bad)]
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub E.limit).const_mul _)
    (tendsto_const_nhds.sub E.limit)
  filter_upwards [eventually_ge_atTop k] with n hn
  calc
    _ ≤ f.wt i * (E.K n (s (v i)).budget - E.lower n) :=
      mul_le_mul_of_nonneg_left (sub_le_sub (E.mono (v i) hn) le_rfl) (f.pos i).le
    _ ≤ ∑ j, f.wt j * (E.K n (s (v j)).budget - E.lower n) :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (f.pos j).le (sub_nonneg.mpr (E.bound n (v j)))) (Finset.mem_univ i)
    _ ≤ E.goal - E.lower n := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, f.sum_one, one_mul]
      exact sub_le_sub ((comparison_fee f (E.fee n)).trans (hm n)) le_rfl

end Exposure

lemma exists_optimal (space : Space s) (fee : ∀ n, IsFee (g n))
    (init : ∃ m, ∀ n, g n (s m).budget ≤ 1)
    (score : Site w B → ℕ → ℝ)
    (cont : ∀ {v t}, Transfer ultra v t → ∀ n,
      Tendsto (fun i => score (v i) n) ultra (𝓝 (score t n))) :
    ∃ m, Optimal score (s m) ∧ (∃ᶠ n in atTop, g n (s m).budget ≤ 2) := by
  obtain ⟨need, count, compact⟩ := space.compact
  obtain ⟨E⟩ := exists_exposure (b := fun m => (s m).budget)
    (fun m => (s m).budget_nonneg) fee init count
  obtain ⟨a, -, above, tend⟩ := exists_seq_strictAnti_tendsto E.goal
  have lim := tend.mono_left ultra_le
  have diagonal (v : ℕ → M) (hv : ∀ i, E.K i (s (v i)).budget ≤ a i) :
      ∃ m ∈ E.face, ∀ n, Tendsto (fun i => score (s (v i)) n) ultra (𝓝 (score (s m) n)) := by
    have h (k) : ∀ᶠ i in ultra, E.K k (s (v i)).budget ≤ a i :=
      ((eventually_ge_atTop k).filter_mono ultra_le).mono fun i hi => (E.mono (v i) hi).trans (hv i)
    obtain ⟨m, ⟨f⟩⟩ := compact v (by
      intro b hb
      obtain ⟨k, C, hC⟩ := E.control b hb
      use C
      filter_upwards [h k, lim.eventually (ge_mem_nhds (lt_add_one _))] with i h1 h2
      exact hC _ (h1.trans h2))
    exact ⟨m, fun k => transfer_fee f (E.fee k) lim (h k), cont f⟩
  have ne : E.face.Nonempty := by
    choose v hv using fun i => E.approx i (above i)
    obtain ⟨m, hm, _⟩ := diagonal v (fun i => (hv i).le)
    exact ⟨m, hm⟩
  obtain ⟨m, hm, win⟩ := optimize ne (score ∘ s)
    (fun v hv => diagonal v (fun i => (hv i i).trans (above i).le))
  refine ⟨m, ?_, E.often m hm⟩
  constructor
  · intro e d hd r
    obtain ⟨v, f, hf⟩ := space.main m e d hd r
    exact ⟨_, (fun i n => win n _ (E.comparison hm f i)), f, hf⟩
  · intro e x hx r
    obtain ⟨v, f, hf⟩ := space.auxiliary m e x hx r
    exact ⟨_, (fun i n => win n _ (E.comparison hm f i)), f, hf⟩

end OAI.NumberTheory.ShaFiniteness.Tensor
