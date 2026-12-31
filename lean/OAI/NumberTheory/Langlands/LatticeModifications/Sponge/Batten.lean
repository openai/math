module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Rectangles at one lamp

A rectangle on X determines a rectangle (a subobject) after pairing
the wire with Y. We compute costs at this single year, for subsequent
use on the joint meal over sequences of years. Includes the input from
a passive gate, and the rules for changing X or changing Y.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT
open scoped Ac

variable {B : Bench} {X Y Z X' Y' Z' D E : B.N}
variable (p : Lamp B) (q : Mor (X ⊗ₒ Y) Z)

/-- Rectangle whiskered up to the joint wire. -/
def batten (U : p.Cut X) : p.Cut Z :=
  (p.eval.map q).push (p.wr U Y)

/-- Loading a passive gate η. -/
def load (η : Mor D (Y ⊗ₒ E)) : Mor (X ⊗ₒ D) (Z ⊗ₒ E) :=
  X ◁ₐ η ≫ₐ (tAssoc X Y E).inv ≫ₐ q ▷ₐ E

variable {p} (h : p.Bright)
include h

lemma rk_wr (U : p.Cut X) (E : B.N) :
    rk (p.wr U E) = rk U * B.rank E := h.len_wr ..

lemma gap_wr (U V : p.Cut X) (E : B.N) :
    gap (p.wr U E) (p.wr V E) = gap U V * B.rank E := by
  unfold gap
  rw [← h.wr_inf, rk_wr h, rk_wr h, sub_mul]

lemma load_batten (η : Mor D (Y ⊗ₒ E)) (U : p.Cut X) :
    (p.eval.map (load q η)).push (p.wr U D) ≤ p.wr (batten p q U) E := by
  rw [load, AF.map_seq, AF.map_seq, Mor.seq_push, Mor.seq_push, batten,
    h.wr_push, Active.wr_passive]
  apply Mor.push_mono
  refine le_trans (Mor.push_mono _ (h.wr_natural ..)) ?_
  rw [← h.wr_assoc, ← Mor.seq_push, ← AF.map_seq,
    IsoA.hom_inv, AF.map_aid, Mor.aid_push]

/-- A small kernel after loading and reduction mod K gives a rectangle bound. -/
lemma load_gate (η : Mor D (Y ⊗ₒ E)) (K : p.Cut Z) (U : p.Cut X) :
    rk U * B.rank D ≤ gap (batten p q U) K * B.rank E +
      rk ((p.eval.map (load q η)).pull (p.wr K E)) := by
  rw [← rk_wr h, ← gap_wr h, ← sub_le_iff_le_add]
  refine le_trans ?_ (gap_mono_left (load_batten q h η U) _)
  rw [Mor.gap_gc]
  exact sub_le_sub_left (rk_mono inf_le_right) _

lemma load_gate_gap (η : Mor D (Y ⊗ₒ E)) (K : p.Cut Z) (U : p.Cut X) :
    rk U * B.rank D ≤ gap (batten p q U) K * B.rank E +
      (len _ (p.eval X) * B.rank D -
        gap ((p.eval.map (load q η)).range) (p.wr K E)) := by
  have m : len _ (p.eval X) * B.rank D = len _ (p.eval (X ⊗ₒ D)) := by
    simpa only [h.wr_top, Sb.rk_top] using (rk_wr h (⊤ : p.Cut X) D).symm
  have fee := (p.eval.map (load q η)).gap_gc ⊤ (p.wr K E)
  rw [Mor.push_top] at fee
  rw [fee, m]
  convert load_gate q h η K U using 2
  simp only [gap, top_inf_eq, Sb.rk_top, sub_sub_cancel]

variable {q}

section Root

variable {q' : Mor (X' ⊗ₒ Y) Z'}
variable {f : Mor (p.eval X) (p.eval X')} {g : Mor (p.eval Z) (p.eval Z')}
  (sq : p.eval.map q ≫ₐ g = p.eye.active.wr f Y ≫ₐ p.eval.map q')
include sq

lemma batten_push (U : p.Cut X) :
    batten p q' (f.push U) = g.push (batten p q U) := by
  rw [batten, batten, ← Mor.seq_push, sq, Mor.seq_push, h.wr_push]

lemma batten_pull (hq : (p.eval.map q).IsIso) (hq' : (p.eval.map q').IsIso)
    (U' : p.Cut X') :
    batten p q (f.pull U') = g.pull (batten p q' U') := by
  apply hq.epic.pull_injective
  rw [batten, batten, hq.monic.pull_push, ← Mor.seq_pull, sq, Mor.seq_pull,
    hq'.monic.pull_push, h.wr_pull]

end Root

section Satellite

/-- If U is represented by the range of an arrow, and moving Y commutes with
that arrow, we can represent both whiskered rectangles by endomorphisms
commuting with the joint move. -/
lemma batten_endos {q' : Mor (X ⊗ₒ Y') Z'}
    {f : Mor (p.eval Y) (p.eval Y')} {g : Mor (p.eval Z) (p.eval Z')}
    (sq : p.eval.map q ≫ₐ g = p.eye.active.wl X f ≫ₐ p.eval.map q')
    (hq : (p.eval.map q).IsIso) (hq' : (p.eval.map q').IsIso)
    (e : Mor (p.eval X) (p.eval X)) (c : p.eye.active.Commute e f) :
    ∃ (d : Mor (p.eval Z) (p.eval Z)) (d' : Mor (p.eval Z') (p.eval Z')),
      d.range = batten p q e.range ∧
      d'.range = batten p q' e.range ∧ d ≫ₐ g = g ≫ₐ d' := by
  have step {T S : B.N} (v : Mor (X ⊗ₒ T) S) (hv : (p.eval.map v).IsIso) :
      ∃ d : Mor (p.eval S) (p.eval S), d.range = batten p v e.range ∧
        p.eval.map v ≫ₐ d = p.eye.active.wr e T ≫ₐ p.eval.map v := by
    rcases hv with ⟨a, ha, ha'⟩
    have ia : a.IsIso := ⟨_, ha', ha⟩
    refine ⟨a ≫ₐ p.eye.active.wr e T ≫ₐ p.eval.map v, ?_, ?_⟩
    · rw [ia.epic.range_seq, Mor.range_seq, batten, h.wr_range]
    · rw [← Mor.seq_assoc, ha, Mor.aid_seq]
  obtain ⟨d, h₁, h₂⟩ := step q hq
  obtain ⟨d', h₁', h₂'⟩ := step q' hq'
  refine ⟨d, d', h₁, h₁', hq.cancel_left.mp ?_⟩
  unfold Active.Commute at c
  rw [← Mor.seq_assoc, h₂, Mor.seq_assoc, sq, ← Mor.seq_assoc, c,
    Mor.seq_assoc, ← h₂', ← Mor.seq_assoc, ← sq, Mor.seq_assoc]

end Satellite

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
