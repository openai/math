module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PadRect
import OAI.NumberTheory.Langlands.Length.SbDist
import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Rectangular approximation estimates
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac} [Tensor S] [Abel S] [Measured S] {X X' Y Y' : S}

/-- Rectangular approximation without padding. -/
def RectNear (U : Sb (X ⊗ₒ Y)) (e : ℝ) : Prop :=
  ∃ V, Rect V ∧ (len S).sbDist U V ≤ e

def RectPair (A B : S) (U : Sb (X ⊗ₒ Y)) (e : ℝ) : Prop :=
  RectNear (padR B (padL A U)) e

variable {U V : Sb (X ⊗ₒ Y)} {d e : ℝ} {A B C D : S}

namespace RectNear
variable (h : RectNear U d)
include h

lemma mono (le : d ≤ e) : RectNear U e :=
  h.imp fun _ hv => ⟨hv.1, hv.2.trans le⟩

lemma change (b : (len S).sbDist V U ≤ e) : RectNear V (e + d) :=
  h.imp fun _ hv => ⟨hv.1, ((len S).sbDist_triangle _ U _).trans (add_le_add b hv.2)⟩

lemma inf (k : RectNear V e) : RectNear (U ⊓ V) (d+e) := by
  obtain ⟨_, u, a⟩ := h
  obtain ⟨_, v, b⟩ := k
  exact ⟨_, u.inf v, ((len S).sbDist_inf ..).trans (add_le_add a b)⟩

lemma sup (k : RectNear V e) : RectNear (U ⊔ V) (d+e) := by
  obtain ⟨_, u, a⟩ := h
  obtain ⟨_, v, b⟩ := k
  exact ⟨_, u.sup v, ((len S).sbDist_sup ..).trans (add_le_add a b)⟩

lemma pull (f : Mor X' X) (g : Mor Y' Y) : RectNear ((f ⊗ₐ g).pull U) d := by
  obtain ⟨_, u, a⟩ := h
  exact ⟨_, u.pull f g, ((len S).sbDist_pull ..).trans a⟩

lemma push (f : Mor X X') (g : Mor Y Y') : RectNear ((f ⊗ₐ g).push U) d := by
  obtain ⟨_, u, a⟩ := h
  exact ⟨_, u.push f g, ((len S).sbDist_push ..).trans a⟩

variable [TensorMeasured S]

lemma left (ha : len S A = 1) : RectNear (padL A U) d := by
  obtain ⟨_, u, a⟩ := h
  exact ⟨_, u.padL A, by rwa [padL_dist, ha, one_mul]⟩

lemma right (ha : len S A = 1) : RectNear (padR A U) d := by
  obtain ⟨_, u, a⟩ := h
  exact ⟨_, u.padR A, by rwa [padR_dist, ha, one_mul]⟩

end RectNear

namespace RectPair

variable [TensorMeasured S] (h : RectPair A B U d)
include h

lemma iso (a : IsoA C A) (b : IsoA D B) : RectPair C D U d := by
  unfold RectPair
  rw [← padR_iso b, ← padL_iso a, padR_pull]
  exact (RectNear.pull h _ _).pull _ _

lemma extend (c : len S C = 1) (d' : len S D = 1) : RectPair (C ⊗ₒ A) (B ⊗ₒ D) U d := by
  unfold RectPair
  rw [padL_assoc, padR_pull, padR_assoc, pad_comm C B]
  exact (((RectNear.left h c).right d').push _ _).pull _ _

lemma extend' (c : len S C = 1) (d' : len S D = 1) : RectPair (A ⊗ₒ C) (D ⊗ₒ B) U d :=
  (h.extend c d').iso (tBraid _ _) (tBraid _ _)

end RectPair

namespace RectApprox

lemma atPair (h : RectApprox U d) (e : ℝ) (he : d < e) :
    ∃ A B, len S A = 1 ∧ len S B = 1 ∧ RectPair A B U e :=
  h e he

lemma mono (h : RectApprox U d) (le : d ≤ e) : RectApprox U e :=
  fun _ lt => h _ (le.trans_lt lt)

lemma nonneg (h : RectApprox U d) : 0 ≤ d := by
  by_contra! hd
  obtain ⟨e, de, e0⟩ := exists_between hd
  obtain ⟨_, _, -, -, _, -, a⟩ := h e de
  exact (not_lt_of_ge (((len S).sbDist_nonneg ..).trans a)) e0

variable [TensorMeasured S]

lemma of_near (h : RectNear U d) : RectApprox U d :=
  fun _ lt => ⟨_, _, len_tUnit S, len_tUnit S,
    ((h.mono lt.le).left (len_tUnit S)).right (len_tUnit S)⟩

lemma of_dist (h : Rect V) (le : (len S).sbDist U V ≤ d) : RectApprox U d :=
  of_near ⟨_, h, le⟩

lemma change (h : RectApprox U d) (b : (len S).sbDist V U ≤ e) :
    RectApprox V (e+d) := by
  intro r lt
  obtain ⟨A, B, l, m, q⟩ := h.atPair (r-e) (by linarith)
  refine ⟨A, B, l, m, ?_⟩
  have dist : (len S).sbDist (padR B (padL A V)) (padR B (padL A U)) ≤ e := by
    rwa [padR_dist, padL_dist, l, m, one_mul, one_mul]
  exact (RectNear.change q dist).mono (by linarith)

lemma pull (h : RectApprox U d) (f : Mor X' X) (g : Mor Y' Y) :
    RectApprox ((f ⊗ₐ g).pull U) d := by
  intro r lt
  obtain ⟨A, B, l, m, q⟩ := h.atPair r lt
  refine ⟨A, B, l, m, ?_⟩
  rw [padL_pull, padR_pull]
  exact RectNear.pull q _ _

lemma push (h : RectApprox U d) (f : Mor X X') (g : Mor Y Y') :
    RectApprox ((f ⊗ₐ g).push U) d := by
  intro r lt
  obtain ⟨A, B, l, m, q⟩ := h.atPair r lt
  refine ⟨A, B, l, m, ?_⟩
  rw [padL_push, padR_push]
  exact RectNear.push q _ _

private lemma two (h : RectApprox U d) (k : RectApprox V e) {r} (lt : d+e < r) :
    ∃ A B, len S A = 1 ∧ len S B = 1 ∧
      ∃ d' e', d'+e' ≤ r ∧ RectPair A B U d' ∧ RectPair A B V e' := by
  obtain ⟨d', ld, hd⟩ := exists_between (show d < r-e by linarith)
  obtain ⟨A, B, l, m, u⟩ := h.atPair d' ld
  obtain ⟨C, D, l', m', v⟩ := k.atPair (r-d') (by linarith)
  exact ⟨_, _, by simp [l, l'], by simp [m, m'], _, _, by linarith,
    u.extend l' m', v.extend' l m⟩

lemma inf (h : RectApprox U d) (k : RectApprox V e) :
    RectApprox (U ⊓ V) (d+e) := by
  intro r lt
  obtain ⟨A, B, l, m, _, _, le, u, v⟩ := two h k lt
  refine ⟨A, B, l, m, ?_⟩
  rw [padL_inf, padR_inf]
  exact (RectNear.inf u v).mono le

lemma sup (h : RectApprox U d) (k : RectApprox V e) :
    RectApprox (U ⊔ V) (d+e) := by
  intro r lt
  obtain ⟨A, B, l, m, _, _, le, u, v⟩ := two h k lt
  refine ⟨A, B, l, m, ?_⟩
  rw [padL_sup, padR_sup]
  exact (RectNear.sup u v).mono le


lemma common {ι : Type*} [Finite ι] {X Y : ι → S}
    {U : ∀ i, Sb (X i ⊗ₒ Y i)} {d e : ι → ℝ}
    (h : ∀ i, RectApprox (U i) (d i)) (lt : ∀ i, d i < e i) :
    ∃ A B, len S A = 1 ∧ len S B = 1 ∧ ∀ i, RectPair A B (U i) (e i) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ A B, len S A = 1 ∧ len S B = 1 ∧
      ∀ i ∈ s, RectPair A B (U i) (e i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, _, len_tUnit S, len_tUnit S, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A, B, l, m, u⟩ := (h i).atPair (e i) (lt i)
    obtain ⟨C, D, l', m', v⟩ := ih
    refine ⟨C ⊗ₒ A, B ⊗ₒ D, by simp [l, l'], by simp [m, m'], ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact u.extend l' m'
    · exact (v j hj).extend' l m

end RectApprox

lemma Rect.approx [TensorMeasured S] (h : Rect U) : RectApprox U 0 :=
  .of_dist h (by simp)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
