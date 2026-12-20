module

public import OAI.NumberTheory.RankCircuits.Torque.Rotor.Core

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Prism
open Assembly Pas NSA ScaleSeq Growth
open Igneous (pencilWidth pencilWidthN shearBase)

private lemma few {S : Type} [Fintype S] {n : ℕ} (f : S → ℝ) (g : S → ℕ)
    (hf : ∀ s t, g s = g t → f s = f t) (hg : ∀ s, g s < n) :
    (Finset.univ.image f).card ≤ n := by
  have h : Function.FactorsThrough f g := fun {s t} => hf s t
  rw [← h.extend_comp (0 : ℕ → ℝ), ← Finset.image_image]
  refine Finset.card_image_le.trans ?_
  simpa using Finset.card_le_card (show Finset.univ.image g ⊆ Finset.range n by
    intro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (hg s))

private lemma few_spoke {S : Type} [Fintype S] {m c : ℕ} (t : Teeth m c) (θ : ℝ)
    (g : S → Fin (2*m)) :
    (Finset.univ.image (spoke c θ ∘ g)).card ≤ 2*c := by
  refine few _ (fun s => tooth m c (g s)) ?_ (fun s => t.limit (g s).isLt)
  intro i j h
  simp only [Function.comp_apply, spoke, center,h]

namespace Rotor
variable {S : Obj.{0}} {m : ℕˢ} {D : Rotor S m} {t : ℝˢ}

@[internal] def halfBit (m : ℕˢ) : Paint (Rows m) :=
  ★(fun i => if i.val < m then 1 else -1)

namespace Valid
variable (h : D.Valid t)
include h

lemma paint_tones [HIdx S] (r : Orders S) : tones (D.paint r) ≤ 2*(comb:ℝˢ) := by
  have t := h.teeth
  standardize with t
  exact_mod_cast few_spoke t D.θ (D.rail.pos r)

lemma paint_printable [HIdx S] {G : Scale} (large : QS 400000 < G) (r : Orders S) :
    Printable G (D.paint r) :=
  ⟨by rtrop [h.paint_tones r], fun i => by rtrop [D.paint_abs r i]⟩

lemma paint_anti (r : Orders S) (i j : S)
    (e : hval (D.pos r i) ≤ hval (D.pos r j)) : D.paint r j ≤ D.paint r i := by
  have p := h.pos.le
  standardize with e p
  exact spoke_mono _ p e

lemma brush_budget (i j : Rows m) {d : ℕˢ} (l : hval j ≤ hval i + d) :
    D.brush i - D.brush j ≤ ((d:ℝˢ)/m + 1/comb)/D.θ := by
  have p := h.pos
  have t := h.teeth
  standardize with p t l; exact t.spoke_sub p l

lemma paint_budget (r : Orders S) (i j : S) {d : ℕˢ}
    (l : hval (D.pos r j) ≤ hval (D.pos r i) + d) :
    D.paint r i - D.paint r j ≤ ((d:ℝˢ)/m + 1/comb)/D.θ := by
  rw [paint,icomp_apply,icomp_apply]; exact h.brush_budget _ _ l

end Valid

lemma seated (r : Orders S) (hr : hpFree D.strip r) :
    ∃ z : HP S (Rows m), hpGet z = D.pos r := by
  standardize with hr; exact ⟨D.rail.routed hr,rfl⟩

namespace Valid
variable (h : D.Valid t)
include h

lemma brush_mean [Nonempty (Rows m)] :
    hexpect (HDist.unif (Rows m)) D.brush = 0 := by
  have t := h.teeth
  standardize with t
  rw [FProb.eval_uniform]
  apply div_eq_zero_iff.mpr
  left
  convert t.spoke_sum D.θ using 2
  congr!

omit h in
private lemma gap_avg {m r : ℕ} (u : Teeth m r) {θ} (p : 0 < θ) :
    (∑ i : Fin (2*m), (spoke r θ i - if i.val < m then 1 else -1)^2) /
      (Finset.univ (α := Fin (2*m))).card ≤ 8*(θ+1/(r:ℝ)) := by
  have mp := u.1
  rw [Finset.card_univ, Fintype.card_fin, div_le_iff₀ (by positivity)]
  exact le_trans (u.spoke_gap p) (le_of_eq (by push_cast; ring))

lemma brush_gap [Nonempty (Rows m)] :
    hexpect (HDist.unif (Rows m)) (fun i => (D.brush i - halfBit m i)^2) ≤
      8*(D.θ+1/comb) := by
  have t := h.teeth
  have p := h.pos
  standardize with t p
  rw [FProb.eval_uniform]
  push_cast
  convert gap_avg t p using 1
  congr!

end Valid

lemma half_pos (r : Orders S) (i : S) :
    halfBit m (D.pos r i) = if D.bit i = ★[q := r i](q.first) then 1 else -1 := by
  standardize
  simp [Rail.pos_chunk]

end Rotor
end OAI.NumberTheory.RankCircuits.Prism
