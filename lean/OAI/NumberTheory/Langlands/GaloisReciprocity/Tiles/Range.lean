module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ray
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutGeometry
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Bands within a pose budget

Keeping the times (including right endpoint) and log masses
in `[-H,H]` ensures the deep reading recipes can be used.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Logic.Langlands.Pulse Real

variable [Scope] [Clock]

/-- Band placed within the budget. -/
structure Docked (H : ∀ [Tick], ℝ) (b : ∀ [Tick], Band) : Prop extends Window b where
  pose : Often (-H ≤ b.t ∧ b.t + b.w ≤ H ∧ |log b.m| ≤ H)

variable {H K : ∀ [Tick], ℝ} {b : ∀ [Tick], Band}

lemma Docked.mono (h : Docked H b) (g : glim H ≤ glim K) : Docked K b :=
  ⟨h.toWindow,by
    pulse [h.pose,g] with hb e
    exact ⟨(neg_le_neg e).trans hb.1, hb.2.1.trans e, hb.2.2.trans e⟩⟩

lemma Docked.row (h : Docked H b) (i : ∀ [Tick], Row) : Docked H (b.cell i) where
  toWindow := h.toWindow.row i
  pose := by
    pulse [h.good,h.pose] with g k
    exact ⟨k.1.trans (g.within i).left,(g.within i).right.trans k.2.1,k.2.2⟩

lemma Docked.time (h : Docked H b) : Often (|b.t| ≤ H) := by
  pulse [h.pose,h.good] with k g
  exact abs_le.mpr ⟨k.1,(le_add_of_nonneg_right g.wp.le).trans k.2.1⟩

lemma Docked.load (h : Docked H b) (M : Mission) (d : ℕ) :
    Often (M.load d b ≤ M.constant d + d * H) := by
  pulse [h.time] with t
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _))

lemma Docked.fits (h : Docked H b) (g : PowerGap rate (glim H).exp) :
    Often (Stage.FitsBand H b) := by
  have e : glim b.w⁻¹ ≤ (glim H).exp := by
    by_contra! m
    exact g.not_moderate (h.width.of_le (ex_pos _).le m.le)
  pulse [e,h.pose,h.good,h.time] with m k g t
  refine ⟨g,t,k.2.2,?_⟩
  rw [exp_neg,← inv_inv b.w]
  exact inv_anti₀ (inv_pos.mpr g.wp) m

lemma Window.placed (h : Window b) (hh : Huge (glim H))
    (t : glim b.t ≺ₙ glim H) (m : glim (log b.m) ≺ₙ glim H) : Docked H b where
  toWindow := h
  pose := by
    pulse [t.abs_lt,m.abs_lt,hh.pos,(t.add hh.2).lt hh.pos.le,h.good] with t m p e g
    rw [abs_of_pos p] at t m
    exact ⟨(abs_le.mp t.le).1,by linarith [g.ws],m.le⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
