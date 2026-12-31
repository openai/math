module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Fractions
public import OAI.NumberTheory.Langlands.UFrame.Module
import Mathlib.Tactic.Linarith

/-!
# The thin-strip KS bound

At each vertex in the allowed layers, the lower cut is an intersection
of rows, with a small independence defect.  Horizontal edges respect
rows.  On each row, edges along the corresponding axis pay.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

open Cube
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Studio} {n : ℕ}

structure Canal (H : I → Studio) (n : ℕ) where
  X : Vtx n → Wire H
  d : ∀ t s, Port H (X s) (X t)

namespace Canal

variable (c : Cash U) (D : Canal H n)

abbrev Pool := ∀ s, Stock H (D.X s)

def stack (k : ℕ) (A : D.Pool) := line fun s : Layer n k => A s

def turn (k : ℕ) := weir fun (t : Layer n (k+1)) (s : Layer n k) => D.d t s

def rate (k : ℕ) (A B : D.Pool) :=
  c.cost (D.stack k A) (D.turn k) (D.stack (k+1) B)

def flow (k : ℕ) (A B : D.Pool) :=
  D.rate c k A B + if k = 0 then 0 else D.rate c (k-1) A B

lemma flow_nonneg (k) (A B : D.Pool) : 0 ≤ D.flow c k A B :=
  add_nonneg (c.cost_nonneg ..) (by split; exact le_rfl; exact c.cost_nonneg ..)

/-- Error multiplier. -/
def noise (n k : ℕ) : ℕ :=
  2*n*Fintype.card (Layer n k) + Fintype.card (Layer n k) + Fintype.card (Layer n (k-1))

def Sparse := ∀ {s t}, ¬ Edge s t → D.d t s = 0

structure Weft (l : ℕ) (A B : D.Pool) (R : Fin n → D.Pool)
    (b : Vtx n → Fin n → U.H ℝ) (e : U.H ℝ) : Prop where
  sparse : D.Sparse
  error : 0 ≤ e
  cover (s) : l ≤ level s → c.gap (meet fun j => R j s) (B s) = 0
  low (s) : l ≤ level s → ∀ j, c.gap (B s) (R j s) = 0
  pledge (s) : l ≤ level s → ∀ j, c.gap (A s) (R j s) ≤ b s j
  total (s) : l ≤ level s → ∑ j, b s j ≤ c.gap (A s) (B s) + e
  paid {s t} : Edge s t → l ≤ level s → ∀ j, c.cost (R j s) (D.d t s) (R j t) = 0
  wage {s t j} : Step s t j → l ≤ level s → b t j ≤ b s j + e
  earns {s t j} : Step s t j → l ≤ level s →
    c.gap (A s) (B s) ≤ c.cost (A s) (D.d t s) (B t) ∨
    c.gap (A s) (R j s) ≤ c.cost (A s) (D.d t s) (R j t)

namespace Weft

variable {c D} {l} {A B : D.Pool} {R : Fin n → D.Pool} {b e}
  (h : D.Weft c l A B R b e)
include h

lemma high {s} (hs : l ≤ level s) : c.gap (A s) (B s) ≤ ∑ j, b s j :=
  (c.rows (h.cover s hs) _).trans (Finset.sum_le_sum fun j _ => h.pledge s hs j)

lemma single {s} (hs : l ≤ level s) (j : Fin n)
    (a : Fin n → U.H ℝ)
    (lo : c.gap (A s) (B s) ≤ ∑ j, a j) (up : ∀ j, a j ≤ b s j) :
    b s j - e ≤ a j := by
  have h₁ : b s j - a j ≤ ∑ i, (b s i - a i) :=
    Finset.single_le_sum (fun i _ => sub_nonneg.mpr (up i)) (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib] at h₁
  linarith [h.total s hs]

lemma edge {s t j} (st : Step s t j) (hs : l ≤ level s) :
    b s j - e ≤ c.cost (A s) (D.d t s) (R j t) := by
  rcases h.earns st hs with u | u
  · apply h.single hs j (fun j => c.cost (A s) (D.d t s) (R j t))
    · exact u.trans (c.cost_rows (h.cover t (by rw [st.edge.level]; omega)) ..)
    · exact fun i => (c.cost_le_gap (h.paid st.edge hs i) _).trans (h.pledge s hs i)
  · exact (h.single hs j (fun i => c.gap (A s) (R i s)) (c.rows (h.cover s hs) _)
      (h.pledge s hs)).trans u

lemma layer {k} (hk : l ≤ k) :
    (∑ j, D.rate c k A (R j)) ≤ D.rate c k A B + Fintype.card (Layer n k)*e := by
  have u (s : Layer n k) : l ≤ level s.val := by rw [s.property]; exact hk
  have v (t : Layer n (k+1)) : l ≤ level t.val := by rw [t.property]; omega
  have p (j) : D.rate c k (R j) (R j) = 0 := by
    apply c.gated; intro t s
    by_cases st : Edge s.val t.val
    · exact h.paid st (u s) j
    · rw [h.sparse st,c.cost_zero]
  have low := c.cost_lower (R := fun j => D.stack k (R j)) (L := D.stack (k+1) B)
    (D := D.stack k B) (S := fun j => D.stack (k+1) (R j))
    (c.line_meet (fun s => h.cover s (u s))) p
    (fun j => c.tied (fun t => h.low t (v t) j)) (D.stack k A)
  have err : (∑ j, c.gap (D.stack k A) (D.stack k (R j))) ≤
      c.gap (D.stack k A) (D.stack k B) + Fintype.card (Layer n k)*e := by
    simp only [stack,c.line_gap]
    rw [Finset.sum_comm]
    have i (s : Layer n k) : (∑ j, c.gap (A s) (R j s)) ≤ c.gap (A s) (B s)+e :=
      (Finset.sum_le_sum fun j _ => h.pledge s (u s) j).trans (h.total s (u s))
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) fun s _ => i s
  rw [Finset.sum_sub_distrib] at low
  unfold rate
  linarith

omit h

abbrev side (k) (j : Fin n) (v : Bool) :=
  {s : Layer n k // s.val j = v}

lemma touch {s t : Vtx n} {j} (e : Edge s t) (u : s j = false) (v : t j = true) :
    Step s t j := by
  obtain ⟨a,h⟩ := e.step
  by_cases p : j = a
  · exact p ▸ h
  rw [h.same _ p,v] at u
  contradiction

lemma outgoing (k) (j : Fin n) (s : side k j false) :
    ∃ t : Layer n (k+1), Step s.val.val t.val j := by
  let t : Vtx n := Function.update s.val.val j true
  have st : Step s.val.val t j :=
    ⟨s.property,Function.update_self ..,fun _ h => (Function.update_of_ne h ..).symm⟩
  exact ⟨⟨t,by rw [st.edge.level,s.val.property]⟩,st⟩

lemma incoming (k) (j : Fin n) (t : side k j true) :
    k ≠ 0 ∧ ∃ s : Layer n (k-1), Step s.val t.val.val j := by
  let s : Vtx n := Function.update t.val.val j false
  have st : Step s t.val.val j :=
    ⟨Function.update_self ..,t.property,fun _ h => Function.update_of_ne h ..⟩
  have := st.edge.level
  rw [t.val.property] at this
  exact ⟨by omega,⟨s,by omega⟩,st⟩

include h

lemma right {k} (hk : l ≤ k) (j : Fin n) :
    (∑ s : side k j false, (b s.val j - 2*e)) ≤ D.rate c k A (R j) := by
  choose t st using outgoing k j
  refine le_trans ?_ (c.matching _ _ _ (fun s => s.val) t ?_)
  · apply Finset.sum_le_sum; intro s _
    have us : l ≤ level s.val.val := by rw [s.val.property]; assumption
    exact (sub_le_sub_left (by linarith [h.error] : e ≤ 2*e) _).trans (h.edge (st s) us)
  · intro a b' ne
    apply h.sparse
    intro ed
    have u := touch ed (st a).src (st b').tgt
    apply ne
    apply Subtype.ext; apply Subtype.ext
    funext i
    by_cases p : i = j
    · rw [p,u.src,(st b').src]
    · rw [u.same i p,(st b').same i p]

lemma left {k} (hk : l ≤ k-1) (j : Fin n) :
    (∑ t : side k j true, (b t.val j - 2*e)) ≤
      if k = 0 then 0 else D.rate c (k-1) A (R j) := by
  cases k with
  | zero =>
    have : IsEmpty (side 0 j true) := ⟨fun t => (incoming _ _ t).1 rfl⟩
    simp
  | succ k =>
    choose s st using fun t => (incoming (k+1) j t).2
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    refine le_trans ?_ (c.matching _ _ _ s (fun t => t.val) ?_)
    · apply Finset.sum_le_sum; intro t _
      have us : l ≤ level (s t).val := by rw [(s t).property]; assumption
      refine le_trans ?_ (h.edge (st t) us)
      linarith [h.wage (st t) us]
    · intro a b' ne
      apply h.sparse; intro ed
      have u := touch ed (st a).src (st b').tgt
      apply ne
      apply Subtype.ext; apply Subtype.ext
      funext i
      by_cases p : i = j
      · rw [p,u.tgt,(st a).tgt]
      · rw [← (st a).same i p,u.same i p]


lemma row {k} (hk : l ≤ k-1) (j : Fin n) :
    (∑ s : Layer n k, (b s j - 2*e)) ≤ D.flow c k A (R j) := by
  rw [← Fintype.sum_fiberwise (fun s => s.val j),Fintype.sum_bool,add_comm]
  exact add_le_add (h.right (by omega) j) (h.left hk j)

lemma pooled {k} (hk : l ≤ k-1) :
    (∑ s : Layer n k, c.gap (A s) (B s)) ≤ D.flow c k A B + noise n k * e := by
  let C l : U.H ℝ := Fintype.card (Layer n l)
  have a : (∑ s : Layer n k, c.gap (A s) (B s)) ≤ ∑ s : Layer n k, ∑ j, b s j :=
    Finset.sum_le_sum (fun s _ => h.high (by rw [s.property]; omega))
  have y := Finset.sum_le_sum (s := Finset.univ) fun j _ => h.row hk j
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at y
  rw [Finset.sum_comm] at y
  have w := h.layer (k := k) (by omega)
  have z := h.layer hk
  unfold flow at y ⊢
  simp only [noise,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  split
  · rename_i eq
    simp only [ite_eq_left eq,add_zero] at y ⊢
    have : 0 ≤ C (k-1) * e := mul_nonneg (Nat.cast_nonneg _) h.error
    dsimp [C] at this
    linarith
  · rename_i ne
    simp only [ite_eq_right ne,Finset.sum_add_distrib] at y
    linarith

end Weft
end Canal
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
