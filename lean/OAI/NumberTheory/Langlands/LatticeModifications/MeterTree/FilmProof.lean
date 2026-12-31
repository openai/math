module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Script.Ledger

/-!
# Batch compiler and film correctness

Proceed by insertion-depth batches. Within one batch, nodes may advance their slot
counters independently. At the end of each batch all carriers have the full cap required
to start the next batch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Digit Rates

variable {T : MeterTree} {p : ℕ} [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (AinfC p) V] [Module ℚ V]

namespace Script

variable (S : Script T p V)

structure Dawn (n : ℕ) (A : Finset T.Edge) (x : T.Row → Tile p V)
    (M : Matrix T.Row T.Row ℚ) : Prop extends S.Ledger A x M where
  mem (e : T.Edge) : e ∈ A ↔ n ≤ e.path.length ∧ e.path.length < S.L
  carry (l : T.Lane) (w : T.Path) (hw : w.length = n) :
    (x (T.carry l w)).L = S.Z l w 0 ∧ S.R.cap n ≤ (x (T.carry l w)).w

def Slot (A : Finset T.Edge) (x : T.Row → Tile p V)
    (l : T.Lane) (w : T.Path) (hw : w.length < T.N) (j : Fin (T.B+1)) : Prop :=
  (x (T.carry l w)).L = S.Z l w j ∧
  S.R.cap (w.length+1) ≤ (x (T.carry l w)).w ∧
  (∀ i, (⟨l, w, hw, i⟩ : T.Edge) ∈ A ↔ j.val ≤ i.val) ∧
  ∀ i : Fin T.B, j.val ≤ i.val →
    S.D.1 ⟨l, w, hw, i⟩ + S.R.cap (w.length+1) ≤ (x (T.carry l w)).w

structure Batch (n : ℕ) (A : Finset T.Edge) (x : T.Row → Tile p V)
    (M : Matrix T.Row T.Row ℚ) : Prop extends S.Ledger A x M where
  low (e : T.Edge) : e ∈ A → n ≤ e.path.length
  future (e : T.Edge) : n < e.path.length → e.path.length < S.L → e ∈ A
  helper (e : T.Edge) (he : e.path.length = n) (done : e ∉ A) :
    (x e.dst).L = S.Z e.lane (some e.slot :: e.path) 0 ∧
      S.R.cap (e.path.length+1) ≤ (x e.dst).w
  slot (l : T.Lane) (w : T.Path) (hw : w.length = n) (hw' : w.length < T.N) :
    ∃ j, S.Slot A x l w hw' j

lemma dawn_zero : ∃ A x M, S.Dawn 0 A x M := by
  refine ⟨_, _, _, S.ledger_init, fun e => by simp, ?_⟩
  intro l w hw
  obtain rfl : w = [] := by simpa using hw
  simp [ntiles, start, S.ins.root, need]

variable {S} {n : ℕ} {A : Finset T.Edge} {x : T.Row → Tile p V}
  {M : Matrix T.Row T.Row ℚ}

lemma Dawn.batch (h : S.Dawn n A x M) (hn : n < S.L) (hB : 0 < T.B) :
    S.Batch n A x M := by
  refine ⟨h.toLedger, fun e he => ((h.mem e).mp he).1,
    fun e h₁ h₂ => (h.mem e).mpr ⟨h₁.le, h₂⟩, ?_, ?_⟩
  · rintro e rfl he; exact absurd ((h.mem e).mpr ⟨le_rfl, hn⟩) he
  rintro l w rfl hw
  obtain ⟨h₁, h₂⟩ := h.carry l w rfl
  refine ⟨0, h₁, ?_, fun i => by simp [h.mem, hn], ?_⟩
  · let e : T.Edge := ⟨l, w, hw, 0, hB⟩
    exact (le_add_of_nonneg_left (S.fit.edge_pos e hn).le).trans
      ((S.fit.high e hn).trans h₂)
  · exact fun i _ => (S.fit.high ⟨l, w, hw, i⟩ hn).trans h₂

lemma src_ne_dst (e f : T.Edge) (h : e.path.length ≤ f.path.length) : e.src ≠ f.dst := by
  intro he
  have he' : T.level e.src.1 ≤ f.path.length := (level_carry _ _).trans h
  rw [he] at he'
  exact (Nat.not_succ_le_self _ he')

lemma Batch.step (h : S.Batch n A x M) (e : T.Edge) (hen : e.path.length = n)
    (hs : S.Slot A x e.lane e.path e.short e.slot.castSucc) :
    ∃ B y N, S.Batch n B y N ∧ B.card < A.card := by
  obtain ⟨hz, _, held, hwidth⟩ := hs
  have he : e ∈ A := (held e.slot).mpr le_rfl
  have heL := h.short e he
  obtain ⟨y, N, hl, same, ⟨hsrc, hcap⟩, hdst⟩ := h.toLedger.step e he
    (fun f hf => src_ne_dst e f (hen.le.trans (h.low _ hf))) hz (hwidth e.slot le_rfl)
  refine ⟨_, _, _, ⟨hl, fun _ hf => h.low _ (Finset.mem_of_mem_erase hf), ?_, ?_, ?_⟩,
    Finset.card_erase_lt_of_mem he⟩
  · intro f hf hf'
    have : f ≠ e := by rintro rfl; exact hf.ne hen.symm
    exact Finset.mem_erase.mpr ⟨this, h.future f hf hf'⟩
  · intro f hf hf'
    by_cases hm : f = e
    · rw [hm]; exact hdst
    have ne : f.dst ≠ e.dst := fun h => hm (Edge.dst_inj h)
    rw [← same _ (Ne.symm (src_ne_dst e f (by rw [hen, hf]))) ne]
    exact h.helper f hf (fun h => hf' (Finset.mem_erase.mpr ⟨hm, h⟩))
  intro l w hw hw'
  by_cases hrow : T.carry l w = e.src
  · obtain ⟨rfl, rfl⟩ := carry_inj hw'.le (hw.trans hen.symm) hrow
    refine ⟨e.slot.succ, hsrc, ?_, ?_, ?_⟩
    · change _ ≤ (y e.src).w
      rw [hcap]; linarith [S.fit.low e heL]
    · intro i
      have : (⟨e.lane, e.path, hw', i⟩ : T.Edge) = e ↔ i = e.slot :=
        ⟨fun h => congrArg Edge.slot h, fun h => by rw [h]⟩
      rw [Finset.mem_erase, held, ne_eq, this, Fin.val_succ, Fin.val_castSucc]; omega
    · intro i hi
      change _ ≤ (y e.src).w
      rw [hcap]; linarith [S.fit.spread e heL i hi]
  obtain ⟨j, hz, hw₀, hh, hwi⟩ := h.slot l w hw hw'
  have ne : T.carry l w ≠ e.dst := by
    intro hd
    have hl := level_carry l w
    rw [hd, hw, ← hen] at hl
    exact Nat.not_succ_le_self _ hl
  refine ⟨j, ?_⟩
  rw [Slot, ← same _ hrow ne]
  refine ⟨hz, hw₀, fun i => ?_, hwi⟩
  have hne : (⟨l, w, hw', i⟩ : T.Edge) ≠ e := fun he => hrow (congrArg Edge.src he)
  rw [Finset.mem_erase, and_iff_right hne, hh]

lemma Dawn.next (h : S.Dawn n A x M) (hn : n < S.L) (hB : 0 < T.B) :
    ∃ B y N, S.Dawn (n+1) B y N := by
  classical
  have hex : ∃ k, ∃ B y N, S.Batch n B y N ∧ B.card = k :=
    ⟨_, _, _, _, h.batch hn hB, rfl⟩
  obtain ⟨B, y, N, g, hk⟩ := Nat.find_spec hex
  have slots (l) (w : T.Path) (hw : w.length = n) (hw' : w.length < T.N) :
      S.Slot B y l w hw' (Fin.last T.B) := by
    obtain ⟨j, hj⟩ := g.slot l w hw hw'
    cases j using Fin.lastCases with
    | last => exact hj
    | cast i =>
      obtain ⟨B', y', N', g', hlt⟩ := g.step ⟨l, w, hw', i⟩ hw hj
      exact False.elim (Nat.find_min hex (hk ▸ hlt) ⟨B', y', N', g', rfl⟩)
  have done (e : T.Edge) (he : e.path.length = n) : e ∉ B := fun h =>
    Nat.not_le_of_gt e.slot.isLt (((slots _ _ he e.short).2.2.1 e.slot).mp h)
  refine ⟨_, _, _, g.toLedger, fun e => ⟨fun he =>
    ⟨(g.low _ he).lt_of_ne (fun heq => done _ heq.symm he), g.short _ he⟩,
    fun h => g.future e h.1 h.2⟩, ?_⟩
  rintro l (_|⟨i, w⟩) hw
  · simp at hw
  obtain rfl : w.length = n := Nat.succ.inj hw
  have hw' := hn.trans_le S.fit.le
  cases i with
  | none =>
    obtain ⟨h1, h2, _⟩ := slots l w rfl hw'
    rw [carry_none, S.ins.onward _ _ hn]
    exact ⟨h1, h2⟩
  | some i =>
    rw [carry_some _ _ _ hw']
    exact g.helper ⟨l, w, hw', i⟩ rfl (done _ rfl)

lemma finished (S : Script T p V) : ∃ x M, S.Ledger ∅ x M := by
  by_cases hB : 0 < T.B
  · have hd (n : ℕ) (hn : n ≤ S.L) : ∃ A x M, S.Dawn n A x M := by
      induction n with
      | zero => exact S.dawn_zero
      | succ n ih =>
        obtain ⟨_, _, _, h⟩ := ih (Nat.le_of_lt hn)
        exact h.next hn hB
    obtain ⟨A, x, M, h⟩ := hd _ le_rfl
    have : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      obtain ⟨h1, h2⟩ := (h.mem _).mp he
      exact (not_lt_of_ge h1) h2
    rw [← this]
    exact ⟨_, _, h.toLedger⟩
  have : S.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ =>
    hB ((Nat.zero_le _).trans_lt e.slot.isLt)
  rw [← this]
  exact ⟨_, _, S.ledger_init⟩

end Script

private theorem fee' [PlayAPI] {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : ℝ} {U X : ι → Submodule (AinfC p) V} {x y P c}
    (h : Play s U x y P c) (hs : 0 < s)
    (hz : ∀ i, (x i).t = 0) (he : (fun i => (x i).L) = X) (le : ∀ i, X i ≤ U i) :
    columnFee s U ((columns X).map (rows (AinfC p) P))
      (fun i ↦ (y i).t) = c := by
  subst X; exact PlayAPI.fee h hs hz le

theorem Script.fee [PlayAPI] (S : Script T p V) (hs : 0 < S.s) :
    columnFee S.s S.U ((columns S.X).map (Rates.rows (AinfC p) S.target)) S.goal =
      (∑ i, S.goal i * S.I i) + S.fare := by
  obtain ⟨x, _, h⟩ := S.finished
  obtain ⟨⟨w, hr⟩, ht⟩ := h.endgame
  rw [← show (fun i => (x i).t) = S.goal from funext ht, add_comm]
  exact fee' (X := S.X) hr hs (fun _ => rfl) rfl (fun i => (S.rows.rail i).le)

theorem film [PlayAPI] : Film where
  fee {p _ V _ _ _ T C D b s L U X I} h hs := by
    obtain ⟨R, Y, Z, h1, h2, h3⟩ := h
    let S : Script T p V := ⟨C, R, D, b, s, L, U, X, I, Y, Z, h1, h2, h3⟩
    exact S.fee hs

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
