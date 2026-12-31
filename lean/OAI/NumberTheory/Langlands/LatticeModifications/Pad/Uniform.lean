module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Exhaustion

/-!
# Uniform lists

Over finite families each year. If we have exhaustion of a shared K for
every selector of a term of each family, with countable stamp index set,
and the measurements are pointwise in the year/term, we obtain common finite
lists approximating to any tolerance uniformly over terms.

Applied to Festival Era assays at fixed width/yaw etc.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

namespace LatticeModifications.Pad
open Filter
open scoped _root_.Topology
set_option autoImplicit false

variable {I : Type} {β : I → Type} [∀ i, Nonempty (β i)] [∀ i, Finite (β i)] {u : Filter I}

private lemma uniform_tail {L : Type} [SemilatticeSup L] [OrderBot L] [Countable L]
    (p : ∀ i, β i → L → Prop) (mono : ∀ i t, Monotone (p i t))
    (h : ∀ v : ∀ i, β i, ∀ᶠ l in atTop, ∀ᶠ i in u, p i (v i) l) :
    ∀ᶠ l in atTop, ∀ᶠ i in u, ∀ t, p i t l := by
  obtain ⟨seq, ms, ts⟩ := exists_seq_monotone_tendsto_atTop_atTop L
  have worst (i) : ∃ t, ∀ t' n, p i t (seq n) → p i t' (seq n) := by
    let ok (t) : Set ℕ := {n | p i t (seq n)}
    have up t : IsUpperSet (ok t) := fun _ _ g a => mono i t (ms g) a
    obtain ⟨t, -, ht⟩ := Set.Finite.exists_minimalFor ok _ (Set.finite_univ) Set.univ_nonempty
    refine ⟨t, fun t' n => ?_⟩
    have sub : ok t ⊆ ok t' :=
      ((up t).total (up t')).elim id (ht (Set.mem_univ t'))
    exact @sub n
  choose v min using worst
  obtain ⟨n, g⟩ := (ts.eventually (h v)).exists
  filter_upwards [eventually_ge_atTop (seq n)] with l gl
  filter_upwards [g] with i gi using fun t => mono i t gl (min i t n gi)

variable {C : ∀ i, β i → Type} [∀ i t, Lattice (C i t)] [∀ i t, Ranked (C i t)]
  (unit : ∀ i, β i → ℝ) (pos : ∀ i t, 0 < unit i t)

/-- A family-wise assertion of approximation by any sufficiently inclusive list. -/
def CommonLists {L : Type} [Preorder L] (u : Filter I)
    (k : ∀ i t, C i t) (f : L → ∀ i t, C i t) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ i in u, ∀ t,
    rdist (k i t) (f l i t) / unit i t < ε

include pos

private lemma uniform_gap {L : Type} [SemilatticeSup L] [OrderBot L] [Countable L]
    (k : ∀ i t, C i t) (f : L → ∀ i t, C i t) (mf : Monotone f)
    (h : ∀ v : ∀ i, β i, Tendsto (fun x : L × I =>
        rdist (k x.2 (v x.2)) (f x.1 x.2 (v x.2)) / unit x.2 (v x.2))
      (atTop.curry u) (𝓝 0)) :
    CommonLists unit u k f := by
  classical
  intro ε ep
  have small (v : ∀ i, β i) :
      ∀ᶠ l in atTop, ∀ᶠ i in u, rdist (k i (v i)) (f l i (v i)) / unit i (v i) < ε / 2 :=
    (h v).eventually (gt_mem_nhds (half_pos ep))
  -- Front gap decreases: on a chain we can find a selector hardest to pass.
  have front : ∀ᶠ l in atTop, ∀ᶠ i in u, ∀ t, gap (k i t) (f l i t) / unit i t < ε / 2 := by
    apply uniform_tail (fun i t l => gap (k i t) (f l i t) / unit i t < ε / 2)
    · intro i t a b le h
      exact lt_of_le_of_lt
        (div_le_div_of_nonneg_right (gap_anti_right (mf le i t) _) (pos i t).le) h
    · exact fun v => (small v).mono fun _ g => g.mono fun _ h =>
        lt_of_le_of_lt (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (gap_nonneg ..)) (pos ..).le) h
  filter_upwards [front] with l gl
  -- Maximize back gap for that particular l.
  have worst (i) : ∃ t, ∀ t',
      gap (f l i t') (k i t') / unit i t' ≤ gap (f l i t) (k i t) / unit i t := by
    let := Fintype.ofFinite (β i)
    obtain ⟨t, -, h⟩ := Finset.univ.exists_max_image
      (fun t => gap (f l i t) (k i t) / unit i t) Finset.univ_nonempty
    exact ⟨t, fun t' => h t' (Finset.mem_univ _)⟩
  choose v max using worst
  obtain ⟨b, hb, bd⟩ := ((eventually_ge_atTop l).and (small v)).exists
  filter_upwards [gl, bd] with i h k'
  intro t
  rw [rdist, add_div, ← add_halves ε]
  refine add_lt_add (h t) ((max i t).trans_lt (lt_of_le_of_lt ?_ k'))
  exact div_le_div_of_nonneg_right
    ((gap_mono_left (mf hb i _) _).trans (le_add_of_nonneg_left (gap_nonneg ..)))
    (pos ..).le

variable [∀ i t, OrderBot (C i t)]

lemma uniform_single {α : Type} [Countable α]
    (k : ∀ i t, C i t) (stamp : α → ∀ i t, C i t)
    (h : ∀ v : ∀ i, β i, Exhausts u (fun i => unit i (v i)) (fun i => k i (v i))
      (fun n i => stamp n i (v i))) :
    CommonLists unit u k (fun L : Finset α => L.sup stamp) := by
  classical
  apply uniform_gap unit pos _ _ (fun _ _ le => Finset.sup_mono le)
  intro v
  simpa only [Finset.sup_apply] using Exhausts.net (@h v)

lemma uniform_joint {ι : Type} [Fintype ι] {α : ι → Type} [∀ j, Countable (α j)]
    (k : ι → ∀ i t, C i t) (stamp : ∀ j, α j → ∀ i t, C i t)
    (h : ∀ (v : ∀ i, β i) j, Exhausts u (fun i => unit i (v i)) (fun i => k j i (v i))
      (fun n i => stamp j n i (v i))) :
    CommonLists unit u (Finset.univ.sup k)
      (fun L : ∀ j, Finset (α j) => Finset.univ.sup fun j => (L j).sup (stamp j)) := by
  classical
  apply uniform_gap unit pos _ _
  · exact fun _ _ le => Finset.sup_mono_fun (fun j _ => Finset.sup_mono (le j))
  · intro v
    simpa only [Finset.sup_apply] using exhaustion_joint (fun i => pos i _) (h v)

end LatticeModifications.Pad
end
end OAI.NumberTheory.Langlands
