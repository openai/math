module
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Lexicographic optimization on a compact set. -/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.Tensor

open Filter Topology

lemma exists_lex_max {A : Set (ℕ → ℝ)} (c : IsCompact A) (ne : A.Nonempty) :
    ∃ x ∈ A, ∀ n, ∀ y ∈ A, (∀ k < n, y k = x k) → y n ≤ x n := by
  let K : ℕ → Set (ℕ → ℝ) :=
    Nat.rec A (fun n S => S ∩ ⋂ y ∈ S, {x | y n ≤ x n})
  have step (n x) : x ∈ K (n+1) ↔ x ∈ K n ∧ ∀ y ∈ K n, y n ≤ x n := by
    rw [show K (n+1) = K n ∩ ⋂ y ∈ K n, {z | y n ≤ z n} from rfl]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have kc (n) : IsCompact (K n) := by
    induction n with
    | zero => exact c
    | succ n ih =>
      apply ih.inter_right
      exact isClosed_iInter (fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply n))
  have kne (n) : (K n).Nonempty := by
    induction n with
    | zero => exact ne
    | succ n ih =>
      obtain ⟨x, hx, max⟩ := (kc n).exists_isMaxOn ih (continuous_apply n).continuousOn
      exact ⟨x, (step n x).mpr ⟨hx, fun _ hy => max hy⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun _ _ h => h.1) kne c (fun n => (kc n).isClosed)
  rw [Set.mem_iInter] at hx
  have mx (n) := ((step n x).mp (hx (n+1))).2
  refine ⟨x, hx 0, fun n y hy e => mx n y ?_⟩
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [step]
    exact ⟨ih (fun k hk => e k (by omega)), fun z hz => (mx _ z hz).trans_eq (e n (by omega)).symm⟩

noncomputable abbrev ultra : Filter ℕ := hyperfilter ℕ

lemma ultra_le : ultra ≤ atTop := Nat.hyperfilter_le_atTop

lemma optimize {M : Type*} {A : Set M} (ne : A.Nonempty) (score : M → ℕ → ℝ)
    (c : ∀ u : ℕ → M, (∀ k, u k ∈ A) → ∃ x ∈ A, ∀ n,
      Tendsto (fun k => score (u k) n) ultra (𝓝 (score x n))) :
    ∃ x ∈ A, ∀ n, ∀ y ∈ A, (∀ k < n, score y k = score x k) → score y n ≤ score x n := by
  have hc : IsCompact (score '' A) := by
    apply IsSeqCompact.isCompact
    intro v hv
    choose u hu eq using hv
    have : score ∘ u = v := funext eq
    subst v
    obtain ⟨x, hx, h⟩ := c u hu
    have lim : Tendsto (score ∘ u) ultra (𝓝 (score x)) := tendsto_pi_nhds.mpr h
    exact ⟨_, ⟨_, hx, rfl⟩, (lim.mapClusterPt.mono ultra_le).tendsto_subseq⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, max⟩ := exists_lex_max hc (ne.image _)
  exact ⟨x, hx, fun n y hy => max n _ ⟨y, hy, rfl⟩⟩

end OAI.NumberTheory.ShaFiniteness.Tensor
