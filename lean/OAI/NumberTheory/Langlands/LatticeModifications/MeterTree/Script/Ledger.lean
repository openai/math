module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Script.Starter

/-!
# Accounting during a meter play

Matrix and tile invariants for each pending helper and each finished-temperature row.
The latter may still be used as a carrier. Carrier width demands will be maintained
separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

open Digit Rates

variable {T : MeterTree} {p : ℕ} [Fact p.Prime]
  {V : Type} [AddCommGroup V] [Module (AinfC p) V] [Module ℚ V]

namespace Script

open Matrix

variable (S : Script T p V)

def edges : Finset T.Edge := Finset.univ.filter (fun e => e.path.length < S.L)

@[simp] lemma mem_edges (e) : e ∈ S.edges ↔ e.path.length < S.L := by simp [edges]

def fare := bill S.D S.b S.s S.L

def tab (e : T.Edge) := S.D.1 e * S.b.delta e + S.s * S.b.loss e

def target := (S.C.top S.L).mat

def goal := mask S.L (temp S.D)

def baseline : Matrix T.Row T.Row ℚ := of (Coat (S.C.top S.L))

/-- State with pending edges A. -/
structure Ledger (A : Finset T.Edge) (x : T.Row → Tile p V)
    (M : Matrix T.Row T.Row ℚ) : Prop where
  reach : S.Reach x M (S.fare - ∑ e ∈ A, S.tab e)
  short (e : T.Edge) (he : e ∈ A) : e.path.length < S.L
  cold (e : T.Edge) (he : e ∈ A) :
    M e.dst = S.baseline e.dst ∧ x e.dst = S.start e.dst
  hot (i : T.Row) (hi : ∀ e ∈ A, i ≠ e.dst) :
    M i = S.target i ∧ (x i).t = S.goal i

lemma level_dst (e : T.Edge) (he : e.path.length < S.L) : T.level e.dst.1 ≤ S.L := he

lemma ledger_init : S.Ledger S.edges (S.ntiles S.pools) S.baseline := by
  refine ⟨?_, fun _ he => by simpa using he, ?_, ?_⟩
  · have h := S.nReached
    rw [NReached, coat_pools] at h
    have : S.fare = (∑ e ∈ S.edges, S.tab e) + ∑ q ∈ S.pools, S.nfee q := rfl
    rw [this, add_sub_cancel_left]
    exact h
  · intro e he
    rw [mem_edges] at he
    simp [ntiles, S.level_dst e he]
  intro i hi
  cases hf : feed i with
  | none =>
    refine ⟨funext fun j => ((S.C.top S.L).mat_none hf j).symm, ?_⟩
    by_cases hl : T.level i.1 ≤ S.L
    · simp [ntiles, start, goal, mask, temp, hf, hl]
    · simp [ntiles, t₀, goal, mask, hl]
  | some e =>
    obtain rfl := feed_eq_some.mp hf
    have he : ¬ e.path.length < S.L := fun h => hi _ ((S.mem_edges _).mpr h) rfl
    have hl : ¬ T.level e.dst.1 ≤ S.L := he
    constructor
    · funext j
      rw [target, Coil.mat_dst]
      simp [baseline, Coil.top, he]
    · simp [ntiles, t₀, goal, mask, hl]

variable {S} {A : Finset T.Edge} {x y : T.Row → Tile p V} {M : Matrix T.Row T.Row ℚ}

lemma Ledger.endgame (h : S.Ledger ∅ x M) :
    S.Reach x S.target S.fare ∧ ∀ i, (x i).t = S.goal i := by
  have hm : M = S.target := Matrix.ext fun i j => congrFun (h.hot i (by simp)).1 j
  subst M
  exact ⟨by simpa using h.reach, fun i => (h.hot i (by simp)).2⟩

lemma Ledger.move (h : S.Ledger A x M) (e : T.Edge) (he : e ∈ A)
    (hs : ∀ f ∈ A, e.src ≠ f.dst)
    (g : MoveStep S.s (S.U e.src) (S.U e.dst) (x e.src) (x e.dst) (y e.src) (y e.dst)
      (S.C.ins e) (S.I e.dst + S.b.delta e) (S.b.loss e) (S.D.1 e))
    (same : ∀ i, i ≠ e.src → i ≠ e.dst → x i = y i) :
    S.Ledger (A.erase e) y (transvection e.dst e.src (S.C.ins e) * M) := by
  have nth (i) (hi : i ≠ e.dst) :
      (transvection e.dst e.src (S.C.ins e) * M) i = M i :=
    funext fun _ => transvection_mul_apply_of_ne _ _ _ _ hi _ _
  constructor
  · have ha : S.fare - ∑ f ∈ A.erase e, S.tab f =
        S.fare - (∑ f ∈ A, S.tab f) + S.tab e := by
      rw [← Finset.add_sum_erase _ _ he]
      ring
    rw [ha]
    exact h.reach.move e.src_ne g same
  · exact fun _ hf => h.short _ (Finset.mem_of_mem_erase hf)
  · intro f hf
    obtain ⟨hne, hf⟩ := Finset.mem_erase.mp hf
    have ne : f.dst ≠ e.dst := fun hd => hne (Edge.dst_inj hd)
    rw [nth _ ne, ← same _ (Ne.symm (hs _ hf)) ne]
    exact h.cold _ hf
  intro i hi
  by_cases hd : i = e.dst
  · subst i
    obtain ⟨h1, h2⟩ := h.cold e he
    have hl := h.short e he
    constructor
    · funext j
      rw [transvection_mul_apply_same, h1, (h.hot _ hs).1]
      symm
      rw [target, Coil.mat_dst]
      simp [baseline, Coil.top, hl]
    · rw [g.temp_h, h2, goal, mask, ite_eq_left (S.level_dst _ hl)]
      simp [start, temp]
  rw [nth _ hd]
  have hy : (y i).t = (x i).t := by
    by_cases h : i = e.src
    · subst i; exact g.temp_c
    rw [same _ h hd]
  rw [hy]
  apply h.hot
  intro f hf
  by_cases he : f = e
  · rw [he]; exact hd
  exact hi f (Finset.mem_erase.mpr ⟨he, hf⟩)

/-- Perform one insertion move. Return minimum carrier and helper width data. -/
lemma Ledger.step (h : S.Ledger A x M) (e : T.Edge) (he : e ∈ A)
    (hs : ∀ f ∈ A, e.src ≠ f.dst)
    (hz : (x e.src).L = S.Z e.lane e.path e.slot.castSucc)
    (hw : S.D.1 e + S.R.cap (e.path.length+1) ≤ (x e.src).w) :
    ∃ y N, S.Ledger (A.erase e) y N ∧
      (∀ i, i ≠ e.src → i ≠ e.dst → x i = y i) ∧
      ((y e.src).L = S.Z e.lane e.path e.slot.succ ∧
        (y e.src).w = S.D.1 e - S.R.defect e.path.length) ∧
      ((y e.dst).L = S.Z e.lane (some e.slot :: e.path) 0 ∧
        S.R.cap (e.path.length+1) ≤ (y e.dst).w) := by
  let c : Tile p V :=
    ⟨(x e.src).t, S.Z e.lane e.path e.slot.succ, S.D.1 e - S.R.defect e.path.length⟩
  let d : Tile p V :=
    ⟨(S.start e.dst).t + S.D.1 e, S.Z e.lane (some e.slot :: e.path) 0,
      S.R.cap (e.path.length+1)⟩
  let y i := if i = e.src then c else if i = e.dst then d else x i
  have same (i) (hi : i ≠ e.src) (hj : i ≠ e.dst) : x i = y i := by simp [y, hi, hj]
  refine ⟨y, _, h.move e he hs ?_ same, same, by simp [y, c], by simp [y, Ne.symm e.src_ne, d]⟩
  simp only [y, ite_eq_left rfl, ite_eq_right (Ne.symm e.src_ne), (h.cold _ he).2]
  have hl := h.short _ he
  have hp := S.fit.pos _ hl
  have hw' : S.D.1 e + d.w ≤ min (x e.src).w (S.start e.dst).w :=
    le_min hw (S.fit.high _ hl)
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, hw', (lt_add_of_pos_right _ hp).trans_le hw'⟩
  · rw [(h.hot _ hs).2, goal, mask, ite_eq_left (e.src_lt.le.trans (S.level_dst _ hl)), Edge.temp_src]
    exact (e.startTemp_dst _).symm
  · rw [hz]; exact S.ins.move _ hl
  · change _ - _ + _ ≤ _
    linarith [S.ins.small _ hl]
  · linarith [S.ins.small _ hl, S.fit.low _ hl]

end Script
end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
