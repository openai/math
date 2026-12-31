module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Daybreak
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ButtonsWind

/-!
# Peeling: independent chips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Peel

open scoped Ac
open Filter
open Supply
open scoped Topology
open PIT

open Stamping

/-- One chip on each axis, other axes idle until their turn. -/
lemma assembled {α : Type} [Fintype α] {N : Ac.{0}} [Tensor N] {r : Graded N Grade}
    {q : ButtonPass r} {Y : α → Tokens} (h : ∀ i, ∃ v, q (Y i) v) :
    ∃ x : Turns r Y, Pressed (fun _ => q) (fun _ => 1) x := by
  classical
  let B (u : Finset α) i := if i ∈ u then Y i else ∅
  let m (u : Finset α) i : ℕ := if i ∈ u then 1 else 0
  suffices ∀ u, ∃ x : Turns r (B u), Pressed (fun _ => q) (m u) x by
    specialize this Finset.univ
    rw [show B Finset.univ = Y by funext i; simp [B]] at this
    simpa [m] using this
  intro u
  induction u using Finset.induction with
  | empty =>
    have y : B ∅ = fun _ => ∅ := by ext; simp [B]
    have z : m ∅ = 0 := by ext; simp [m]
    rw [y, z]
    exact ⟨_, .idle⟩
  | insert i u hi ih =>
    let d : Aim α := fun j => decide (j = i)
    have c : clear d := by
      intro a b ne
      by_cases h : a = i
      · subst a; exact Or.inr (decide_eq_false ne.symm)
      exact Or.inl (decide_eq_false h)
    have p : m (insert i u) = m u + inc d := by
      funext j
      by_cases e : j = i
      · simp [e, m, inc, d, hi]
      · simp [e, m, inc, d]
    obtain ⟨x, hx⟩ := ih
    obtain ⟨v, hv⟩ := h i
    rw [p]
    refine ⟨_, .add hx c hv (fun j => ?_)⟩
    by_cases e : j = i
    · constructor <;> simp [e, B, hi, d, pay]
    · constructor <;> simp [e, B, d, pay]

variable {I : Type} {s : Station I} {M : Machine I} {p : Lamps M}

def Ready (s : Station I) (i : I) (w : Qty) (A : Tokens) :=
  A ⊆ (s.K i).tokens ∧ A.Fits s.F ∧ A.Plain ∧ A.width = w

lemma Ready.empty (i) : Ready s i 0 ∅ := by
  simp [Ready, Tokens.Fits, Tokens.Plain]
  funext i
  simp [Tokens.width]

lemma Ready.union {i w u A B} (h : Ready s i w A) (k : Ready s i u B)
    (d : Disjoint A B) : Ready s i (w+u) (A ∪ B) := by
  obtain ⟨ha, fa, pa, rfl⟩ := h
  obtain ⟨hb, fb, pb, rfl⟩ := k
  exact ⟨Finset.union_subset ha hb, fa.union fb,
    fun t ht => (Finset.mem_union.mp ht).elim (pa t) (pb t), Tokens.width_union d⟩

lemma readyFull {n i w} {Y : Fin n → I → Tokens} (h : ∀ j, Ready s i w (Y j i))
    (d : Pairwise (fun j k => Disjoint (Y j i) (Y k i))) :
    Ready s i (n • w) (full Y i) := by
  suffices ∀ u : Finset (Fin n), Ready s i (u.card • w) (u.biUnion fun j => Y j i) by
    simpa [full] using this Finset.univ
  intro u
  induction u using Finset.induction with
  | empty => simpa using Ready.empty (s := s) i
  | insert j u hj ih =>
    rw [Finset.card_insert_of_notMem hj, succ_nsmul', Finset.biUnion_insert]
    apply (h j).union ih
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨k, hk, hk'⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (d (ne_of_mem_of_not_mem hk hj)) hk' ha

lemma spareFull {n} {Y : Fin n → I → Tokens} (h : ∀ j, RoleSpare s.U (Y j)) :
    RoleSpare s.U (full Y) := by
  suffices ∀ u : Finset (Fin n), RoleSpare s.U (fun i => u.biUnion fun j => Y j i) from
    this Finset.univ
  intro u
  induction u using Finset.induction with
  | empty =>
    simp only [Finset.biUnion_empty]
    exact Buffered.empty
  | insert j u hj ih =>
    simp only [Finset.biUnion_insert]
    exact (h j).union ih

structure Kit (s : Station I) (b : ℕ) (w : Qty) (c : ℚ) {n : ℕ}
    (Y : Fin n → I → Tokens) : Prop where
  ready j : ∀ᶠ i in s.U.f, Ready s i w (Y j i)
  strike : 0 < c → ∀ j, ∀ᶠ i in s.U.f, Struck s.F (s.K i) b (Y j i)
  spare j : RoleSpare s.U (Y j)
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (Y j i) (Y k i))

variable {n b : ℕ} {w : Qty}

lemma kit (ht : s.trim = RoleSpare s.U)
    (hs : s.starts = (fun i => (s.K i).Struck s.F b))
    {Y : Fin n → I → Tokens} (h : Block s w Y) (c) : Kit s b w c Y where
  ready j := by
    filter_upwards [(h.steps j).allowed.valid, (h.steps j).allowed.fits,
      (h.steps j).terms, (h.steps j).width] with i a f t e
    exact ⟨a, f, t.1, e⟩
  strike _ j := by
    have v := (h.steps j).terms
    rw [hs] at v
    exact v.mono fun _ h => h.2
  spare j := ht ▸ (h.steps j).trim
  disj := h.disj

lemma kitFull {k c} {Y : Fin k → Fin n → I → Tokens} (h : ∀ j, Kit s b w c (Y j))
    (g : ∀ᶠ i in s.U.f, Pairwise (fun j l => Disjoint (full (Y j) i) (full (Y l) i))) :
    Kit s b (n • w) 0 (fun j => full (Y j)) where
  ready j := by
    filter_upwards [eventually_all.mpr (h j).ready, (h j).disj] with i a d
    exact readyFull a d
  strike v := (lt_irrefl _ v).elim
  spare j := spareFull (s := s) (h j).spare
  disj := g

variable {d : ℕ} {Y : Fin (d+1) → I → Tokens} {c : ℚ} {punch : Brand M}

lemma pitch (h : Kit s b w c Y) (mints : Mints s punch) :
    ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), Pitched s b punch d 1 w c f := by
  have strike : ∀ᶠ i in s.U.f, 0 < c → ∀ j, Struck s.F (s.K i) b (Y j i) := by
    by_cases hc : 0 < c
    · exact (eventually_all.mpr (h.strike hc)).mono fun _ v _ => v
    · exact .of_forall fun _ f => (hc f).elim
  have inst (i) : Nonempty (Turns (M.R i) (fun j => Y j i)) := ⟨⟨0, fun _ => 0⟩⟩
  have v : ∀ᶠ i in s.U.f, ∃ x : Turns (M.R i) (fun j => Y j i),
      Pressed (fun _ => spark s b punch w c i) (fun _ => 1) x := by
    filter_upwards [eventually_all.mpr h.ready, strike, mints] with i a st m
    apply assembled
    intro j
    obtain ⟨v, f, l, e⟩ := a j
    obtain ⟨z, pz, rz⟩ := m c _ v f l
    exact ⟨z, v, f, l, e, fun hc => st hc j, rz, pz⟩
  obtain ⟨x, hx⟩ := s.U.eventually_exists.mp v
  exact ⟨fun i => (x i).C, fun j i => (x i).send j, hx, h.disj, spareFull (s := s) h.spare⟩

lemma runs {E : Battery M} {f : ∀ j, StepOp (Y j) E}
    (h : Pitched s b punch d 1 w c f) :
    ∀ᶠ i in s.U.f, ∃ v, (Forge.mixer f i).Runs (M.bench i).rank v := by
  filter_upwards [h.armed] with i a
  obtain ⟨v, hv, -⟩ := a.runs (fun _ => zero_lt_one)
    (M.bench i).rank_tensor (M.bench i).rank_unit (fun _ _ h => h.2.2.2.2.2.1)
  exact ⟨v, hv⟩
