module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.VigilSight
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FlashCosts

/-! Small wire implies small raw reader value and scalar cost. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office

open Filter

variable {I D : Type} {M : Machine I} {U : UFrame I}
    {o : Office M D} (s : o.toViewer.Sight U)
    {p : Sheet M.N D} {b : ℝ} (k : M.SmallWire U p.box b)

include s k

private lemma cap : ∀ᶠ i in U.f, (o.ink i).ν (o.ports p i).X ≤ b := by
  filter_upwards [s,k] with i h g
  exact (h _).trans g

variable [Serre.Available.{0}]

lemma len_le_of_small :
    len _ ((o.reader U).obj p) ≤ b :=
  Ports.pixel_le (cap s k)

private lemma aux {c : Sun M} {δ : ℝ} (v : c.Visible o.toViewer U δ)
    (d : 0 ≤ δ) (f : MX M p.box p.box)
    (h : ∀ᶠ i in U.f, o.map f i = c.acts o.toViewer i (M.value p.box i)) :
    len _ (pixel U (o.ports p)) - (len _).rk (flash U (o.ports p) (o.ports p) (o.map f)) ≤ δ * b := by
  obtain ⟨a, ha⟩ := v
  refine ((o.ports p).focused U (cap s k)).defect_flash_le a (b := δ * b) (f := o.map f) ?_ ?_
  · filter_upwards [ha,h] with i t e
    exact e.trans (t (M.value p.box i)).1
  · filter_upwards [ha,k] with i t g
    rw [Film.cost_reimage]
    exact (t (M.value p.box i)).2.trans (mul_le_mul_of_nonneg_left g d)

lemma defect_le_of_visible {c : Sun M} {δ : ℝ} (v : c.Visible o.toViewer U δ)
    (d : 0 ≤ δ) (f : MX M p.box p.box)
    (h : ∀ᶠ i in U.f, o.map f i = c.acts o.toViewer i (M.value p.box i)) :
    len _ ((o.reader U).obj p) - (len _).rk ((o.reader U).map p p f) ≤ δ * b :=
  aux s k v d f h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Office
