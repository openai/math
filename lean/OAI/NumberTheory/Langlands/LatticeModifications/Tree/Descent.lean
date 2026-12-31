module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Generation
import Mathlib.Tactic.Choose

/-!
# Descent along the rows

Algebraic core of the gluing property at a new edge; cf. P4
`trees:quotient`. Let

* C be the additive category at the old active slot;
* r : A → E be the old row;
* F, G be the evaluation functors on either side of the new edge;
* β : F → G be a family of natural transformations.

We want to show that if a family out of FA factors through F(r)
and through β(A) in the two directions, then it factors through
F(r) followed by β(E), or equivalently β(A) followed by G(r).

Here we show it using:

* generation on F(r) and β(E),
* all sufficiently large finite subfamilies of r have
  "kernels with small β-generation defect" as specified in
  `Descent.kernel`.

Proof: Show that the given maps from GA descend through G(r).
Test finitely many rows at a time; a finite list of those maps can be
combined into a single map on G applied to the direct sum.
That map respects the kernel up to the stated small defect
by naturality and the other factorization property.
Thus we have an approximate graph; at limit the subobject generated
is a true graph.

This version of the argument is convenient for arbitrary rows without
partition formalism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree

open Filter
open scoped Ac

variable {C V : Ac.{0}} [Abel V] [Measured V] {M N : Type} {A E : C}
  {F G : AF C V}

/-- Hypotheses for descent. K in `kernel` plays the role of
kernel on a sufficiently large finite subfamily. P is an auxiliary
predicate on objects, required on finite sums of A. -/
structure Descent (r : M → Mor A E) (β : N → AT F G) (P : C → Prop) : Prop where
  old : Generates (fun m => F.map (r m))
  edge : Generates (fun n => (β n).app E)
  base : P A
  sum {D} : P D → P (bip A D)
  kernel {ε : ℝ} : 0 < ε →
    ∀ᶠ s : Finset M in atTop, ∀ (D) (v : Mor D E), P D →
      (∀ m ∈ s, ∃ i : Mor A D, i ≫ₐ v = r m) →
      ∃ (K : C) (k : Mor K D), k ≫ₐ v = 0 ∧
        ExactA (G.map k) (G.map v) ∧ Defect (fun n => (β n).app K) ε

namespace Descent

variable {r : M → Mor A E} {β : N → AT F G} {P : C → Prop}
  (h : Descent r β P) {Q : V}
include h

private lemma combine (a : N → Mor (F E) Q) (b : M → Mor (G A) Q)
    (hc : ∀ m n, (β n).app A ≫ₐ b m = F.map (r m) ≫ₐ a n)
    (s : Finset M) :
    ∃ D, P D ∧ ∃ (v : Mor D E) (d : Mor (G D) Q),
      (∀ n, (β n).app D ≫ₐ d = F.map v ≫ₐ a n) ∧
      ∀ m ∈ s, ∃ i : Mor A D, i ≫ₐ v = r m ∧ G.map i ≫ₐ d = b m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨A, h.base, 0, 0, fun n => by simp, by simp⟩
  | @insert m s _ ih =>
    obtain ⟨D, hD, v, d, heq, hfact⟩ := ih
    let d' : Mor (G (bip A D)) Q := G.map bip.fst ≫ₐ b m + G.map bip.snd ≫ₐ d
    have hl : G.map bip.inl ≫ₐ d' = b m := by
      simp only [d', Mor.seq_add, ← Mor.seq_assoc, ← G.map_seq]
      simp
    have hr : G.map bip.inr ≫ₐ d' = d := by
      simp only [d', Mor.seq_add, ← Mor.seq_assoc, ← G.map_seq]
      simp
    refine ⟨_, h.sum hD, bip.desc (r m) v, d', fun n => ?_, ?_⟩
    · rw [bip.desc, F.map_add, F.map_seq, F.map_seq, Mor.add_seq]
      simp only [d', Mor.seq_add, ← Mor.seq_assoc, ← (β n).natural]
      simp only [Mor.seq_assoc, hc, heq]
    · intro m' hm'
      rcases Finset.mem_insert.mp hm' with rfl|hm'
      · exact ⟨bip.inl, bip.inl_desc .., hl⟩
      obtain ⟨i, h₁, h₂⟩ := hfact _ hm'
      exact ⟨i ≫ₐ bip.inr,
        by rw [Mor.seq_assoc, bip.inr_desc, h₁],
        by rw [G.map_seq, Mor.seq_assoc, hr, h₂]⟩

/-- Span bound for any row factoring compatibly over β. -/
lemma span_le [LengthComplete V] (a : N → Mor (F E) Q) (b : M → Mor (G A) Q)
    (hc : ∀ m n, (β n).app A ≫ₐ b m = F.map (r m) ≫ₐ a n) :
    (len V).sb (span b) ≤ len V (G E) := by
  apply le_of_forall_pos_le_add
  intro ε hp
  refine le_of_tendsto (span_limit b) ((h.kernel hp).mono ?_)
  intro s hker
  obtain ⟨D, hD, v, d, heq, hfact⟩ := h.combine a b hc s
  have hr : finiteRange b s ≤ d.range := finiteRange_le (fun m hm => by
    obtain ⟨i, _, hi⟩ := hfact m hm
    rw [← hi]
    exact Mor.range_seq_le ..)
  obtain ⟨K, k, hk, hex, hdef⟩ := hker D v hD (fun m hm => by
    obtain ⟨i, hi, _⟩ := hfact m hm
    exact ⟨i, hi⟩)
  have he := hdef (G.map k ≫ₐ d) (fun n => by
    rw [← Mor.seq_assoc, ← (β n).natural, Mor.seq_assoc, heq, ← Mor.seq_assoc,
      ← F.map_seq, hk, F.map_zero, Mor.zero_seq])
  have hin := (len V).le_rk_seq_add (G.map k) d
  rw [← (len V).rk_add hex, add_left_comm, add_le_add_iff_left] at hin
  rw [add_comm]
  exact le_trans ((len V).sb_mono hr) (hin.trans (add_le_add he ((len V).rk_le_tgt _)))

private lemma zero {q : Mor (G E) Q}
    (hq : ∀ m n, (β n).app A ≫ₐ G.map (r m) ≫ₐ q = 0) : q = 0 := by
  refine h.edge.zero fun n => h.old.zero fun m => ?_
  rw [← Mor.seq_assoc, (β n).natural, Mor.seq_assoc]
  exact hq m n

lemma generates : Generates (fun m => G.map (r m)) :=
  Generates.of_zero fun _ hq => h.zero fun m _ => by rw [hq, Mor.seq_zero]

/-- A family on G(A) compatible along the new edge with one on F(E)
descends along G(r). -/
theorem factors [LengthComplete V] (a : N → Mor (F E) Q) (b : M → Mor (G A) Q)
    (hc : ∀ m n, (β n).app A ≫ₐ b m = F.map (r m) ≫ₐ a n) :
    Factors (fun m => G.map (r m)) b := by
  apply h.generates.factors
  apply h.span_le (fun n => bip.lift ((β n).app E) (a n))
  intro m n
  rw [bip.seq_lift, bip.seq_lift, hc, (β n).natural]

/-- Consequently, the joint row is generating and has the desired
gluing property. Allows an isomorphism for the common source. -/
theorem join [LengthComplete V] {S : V} (i : IsoA S (F A))
    (x : M → Mor S (F E)) (y : N → Mor S (G A)) (z : M × N → Mor S (G E))
    (hx : ∀ m, x m = i.hom ≫ₐ F.map (r m))
    (hy : ∀ n, y n = i.hom ≫ₐ (β n).app A)
    (hz : ∀ m n, z (m,n) = y n ≫ₐ G.map (r m)) :
    Generates z ∧
    ∀ ⦃T : V⦄ (u : M × N → Mor S T), Factors z u ↔
      (∀ n, Factors x (fun m => u (m,n))) ∧
      (∀ m, Factors y (fun n => u (m,n))) := by
  constructor
  · refine Generates.of_zero fun _ hq => h.zero fun m n => i.hom_epic.cancel.mp ?_
    rw [← Mor.seq_assoc, ← hy, ← Mor.seq_assoc, ← hz, hq, Mor.seq_zero]
  intro T u
  constructor
  · rintro ⟨q, hq⟩
    constructor
    · refine fun n => ⟨(β n).app E ≫ₐ q, fun m => ?_⟩
      have : z (m,n) = x m ≫ₐ (β n).app E := by
        rw [hz, hy, hx, Mor.seq_assoc, Mor.seq_assoc, (β n).natural]
      change u (m,n) = _
      rw [hq, this, Mor.seq_assoc]
    · refine fun m => ⟨G.map (r m) ≫ₐ q, fun n => ?_⟩
      change u (m,n) = _
      rw [hq, hz, Mor.seq_assoc]
  · rintro ⟨h₁, h₂⟩
    choose a ha using h₁
    choose b hb using h₂
    have hc m n : (β n).app A ≫ₐ b m = F.map (r m) ≫ₐ a n := by
      apply i.hom_epic.cancel.mp
      rw [← Mor.seq_assoc, ← hy, ← hb, ha, hx, Mor.seq_assoc]
    obtain ⟨q, hq⟩ := h.factors a b hc
    refine ⟨q, fun (m,n) => ?_⟩
    rw [hz, Mor.seq_assoc, ← hq]
    exact hb m n

end Descent

end OAI.NumberTheory.Langlands.LatticeModifications.Tree
