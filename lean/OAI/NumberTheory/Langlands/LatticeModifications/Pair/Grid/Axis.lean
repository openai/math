module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Dimension shifting through a positive resolution

If a one-sided infinite complex of positives is pointwise exact, its
differentials pass recognition tests, hence admit positive image,
kernel, and cokernel. Both orientations are allowed; going toward
arbitrarily negative homological indices uses eventual vanishing at
the end of each test.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid

open scoped Ac

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} [Abel E]
  {X Y Z : C.ac} {f : Mor X Y} {g : Mor Y Z}

private theorem balance {A B : E} (q : Mor A B) (S : Sb A) (T : Sb B) :
    q.pull T = S ⊔ q.ker ↔ T ⊓ q.range = q.push S := by
  constructor
  · intro h
    rw [← Mor.push_pull, h, Mor.push_sup, Mor.push_ker, sup_bot_eq]
  · intro h
    rw [← Mor.pull_push, ← h, Mor.pull_inf, Mor.pull_range, inf_top_eq]

variable (G : Grid s C E)

def Check (f : Mor X Y) (t : s.Test) (k : ℕ) : Prop :=
  (G.edge Y t k).pull ((G.eval _).map f).range =
    ((G.eval _).map f).range ⊔ (G.edge Y t k).ker

/-- Eventual vanishing along tests. -/
def Short : Prop :=
  ∀ t : s.Test, ∃ N, ∀ k ≥ N, ∀ X, IsZeroA (G.eval (s.atTerm t k) X)

variable {G}

lemma check_iff (ex : ∀ i, ExactA ((G.eval i).map f) ((G.eval i).map g)) (t k) :
    G.Check f t k ↔
    (G.edge Z t k).ker ⊓ ((G.eval _).map g).range =
      ((G.eval _).map g).push (G.edge Y t k).ker := by
  rw [Check, (ex _).range, (ex _).range, sup_comm, ← Mor.ker_seq,
    ← G.edge_natural g, Mor.ker_seq, balance]

namespace Good

variable (h : G.Good)
include h

lemma accepts_check (hy : G.Pos Y) (hf : ∀ t k, G.Check f t k) : G.Accepts f :=
  fun t => ⟨by rw [hf, (h.tests hy t).monic.ker, sup_bot_eq],
    fun i => by rw [hf, sup_comm, ((h.tests hy t).exact i).range]⟩

lemma check_zero (hy : G.Pos Y) (hz : G.Pos Z)
    (ex : ∀ i, ExactA ((G.eval i).map f) ((G.eval i).map g)) (t) :
    G.Check f t 0 := by
  rw [check_iff ex, (h.tests hy t).monic.ker, (h.tests hz t).monic.ker,
    bot_inf_eq, Mor.push_bot]

lemma check_succ (hy : G.Pos Y) (hz : G.Pos Z)
    (ex : ∀ i, ExactA ((G.eval i).map f) ((G.eval i).map g)) (t k) :
    G.Check f t (k+1) ↔ G.Check g t k := by
  rw [check_iff ex, ← ((h.tests hy t).exact k).range, ← ((h.tests hz t).exact k).range,
    ← Mor.range_seq, ← G.edge_natural, Mor.range_seq, inf_comm, ← balance]
  rfl

variable {A : ℕ → C.ac}

/-- Right-infinite resolution. No initial monicity necessary. -/
theorem accepts_right {d : ∀ m, Mor (A m) (A (m+1))}
    (pos : ∀ m, G.Pos (A m))
    (ex : ∀ m i, ExactA ((G.eval i).map (d m)) ((G.eval i).map (d (m+1)))) (m) :
    G.Accepts (d m) := by
  apply h.accepts_check (pos _)
  intro t k
  induction k generalizing m with
  | zero => exact h.check_zero (pos _) (pos _) (ex m) _
  | succ k ih => exact (h.check_succ (pos _) (pos _) (ex m) t k).mpr (ih _)

/-- Left-infinite resolution. No final epicity necessary. -/
theorem accepts_left {d : ∀ m, Mor (A (m+1)) (A m)}
    (short : G.Short)
    (pos : ∀ m, G.Pos (A m))
    (ex : ∀ m i, ExactA ((G.eval i).map (d (m+1))) ((G.eval i).map (d m))) (m) :
    G.Accepts (d m) := by
  apply h.accepts_check (pos _)
  intro t k
  obtain ⟨N,hN⟩ := short t
  suffices ∀ r m k, N ≤ k+r → G.Check (d m) t k from this N m k (by omega)
  intro r
  induction r with
  | zero =>
    intro m k hk
    rw [Check, (hN k hk _).eq_from (G.edge (A m) t k), Mor.zero_pull,
      Mor.ker_zero, sup_top_eq]
  | succ r ih =>
    intro m k hk
    exact (h.check_succ (pos _) (pos _) (ex m) t k).mp (ih _ _ (by omega))

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
