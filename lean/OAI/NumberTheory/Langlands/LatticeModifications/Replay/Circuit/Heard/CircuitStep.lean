module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Listen
import Mathlib.Tactic.Linarith

/-! # Appending and eliminating circuit witnesses -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {K J : Type} [Fintype K] [Fintype J]
variable {B : D} {M : Layout B} {X : K → D}

namespace Circuit
variable {p ε : ℝ} {f : Test B X}

lemma Heard.paid (h : Heard M f p ε) {p' ε'} (hp : p ≤ p') (he : ε ≤ ε') :
    Heard M f p' ε' := by
  obtain ⟨c,hc,hz,hw,ha⟩ := h
  refine ⟨c,hc.trans hp,hz.trans hp,fun U x z =>
    (hw U x z).trans (by gcongr),fun U x => ?_⟩
  obtain ⟨z,hz⟩ := ha U x
  exact ⟨z,hz.trans (by gcongr)⟩

lemma Heard.immediate {Y : D} (l : (i : K) → M.Λ → Mor (X i) Y)
    (nn : 0 ≤ p) (bd : len D Y ≤ p)
    (h : ∀ U x, |f U x - (len D).rk (∑ i, x i ≫ₐ tap M (l i))| ≤ ε) :
    Heard M f p ε := by
  let c : Circuit M X := ⟨Y,l,Empty,(fun i => Empty.elim i),(fun i => Empty.elim i)⟩
  have w (U : D) x (z : Beats B c.Z U) : |f U x - c.loss x z| ≤ ε := by
    simpa only [loss,c,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h U x
  refine ⟨c,bd,by simpa [c],fun U x z => ?_,fun U x => ⟨(fun i => Empty.elim i),?_⟩⟩
  · linarith only [(abs_le.mp (w U x z)).2]
  · linarith only [(abs_le.mp (w U x (fun i => Empty.elim i))).1]

lemma Heard.approx {f' : Test B X} (h : Heard M f p ε) {δ : ℝ}
    (near : ∀ U x, |f' U x - f U x| ≤ δ) :
    Heard M f' p (ε + δ) := by
  obtain ⟨c,hc,hz,hw,ha⟩ := h
  refine ⟨c,hc,hz,fun U x z => ?_,fun U x => ?_⟩
  · linarith only [(abs_le.mp (near U x)).2,hw U x z]
  · obtain ⟨z,h⟩ := ha U x
    exact ⟨z,by linarith only [h,(abs_le.mp (near U x)).1]⟩

variable {W : K ⊕ J → D} {g : Test B W} {q δ : ℝ}

/-- If our test is the existential projection of the bigger test, we can pay
for the extra wires to test it. -/
lemma Heard.project
    {f : Test B (fun i => W (.inl i))}
    (h : Heard M g p ε) (nn : 0 ≤ q) (cost : ∑ j, len D (W (.inr j)) ≤ q)
    (snd : ∀ U x y, f U x ≤ g U (Beats.both x y) + δ)
    (cmp : ∀ U x, ∃ y, g U (Beats.both x y) ≤ f U x + δ) :
    Heard M f (p+q) (ε + δ) := by
  obtain ⟨c,hc,hz,hw,ha⟩ := h
  let d : Circuit M (fun i => W (.inl i)) := ⟨c.Y,fun i => c.inp (.inl i),
    J ⊕ c.S,Sum.elim (fun j => W (.inr j)) c.Z,
    fun | .inl j => c.inp (.inr j) | .inr i => c.aux i⟩
  have e (U : D) x (z : Beats B d.Z U) :
      d.loss x z =
      c.loss (Beats.both x (fun j => z (Sum.inl j))) (fun i => z (Sum.inr i)) := by
    simp only [loss,d,Fintype.sum_sum_type,add_assoc]
    rfl
  refine ⟨d,hc.trans (le_add_of_nonneg_right nn),?_,fun U x z => ?_,fun U x => ?_⟩
  · simp only [d,Fintype.sum_sum_type]
    exact (add_le_add cost hz).trans_eq (add_comm ..)
  · rw [e, ← add_assoc]
    exact (snd ..).trans (add_le_add (hw ..) le_rfl)
  · obtain ⟨y,h⟩ := cmp U x
    obtain ⟨z,hz⟩ := ha U (Beats.both x y)
    refine ⟨Beats.both y z, ?_⟩
    rw [e]
    exact hz.trans ((add_le_add h le_rfl).trans_eq (by abel))

end Circuit
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
