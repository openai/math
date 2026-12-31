module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Lace
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Generic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseRead

/-!
# Port action and peeling

Port action (`lace`) preserves readings and respects peeling.
Also, the peel relation is closed among readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter OrderDual
open scoped Topology

variable {R : Arith} {K : Sky} {S : Static} (k : Seat R K) (b : MountOp S R)
  {A B : Alphabet}

theorem lace_gate (e : A.Gate B) (x : k.Ink (b.r.tile A)) :
    k.lace b e.port x = k.changeCoeff _ _ (b.r.iso e).bdlGen x := by
  funext w
  exact b.r.weave_gate _ _ _

theorem lace_left (B : Alphabet) (x : k.Ink (b.r.tile A)) :
    k.lace b (.left A B) x =
      k.changeCoeff _ _ (b.r.mulIso A B).bdlGen (k.cyl _ (b.r.tile B) x) := by
  funext w
  rw [lace_apply, laceAt, b.r.weave_left, Sb.tensor_top]
  rfl

variable {k b}
  {f g H : Profile K.G} {P : k.Peeler}

theorem ReadLaw.lace (h : k.ReadLaw) (p : Port A B)
    {x} (hx : k.Read (b.r.tile A) f x) :
    k.Read (b.r.tile B) f (k.lace b p x) := by
  obtain ⟨D, e, rfl⟩ := p.exists_gate
  rw [lace_trans, lace_left, lace_gate]
  exact h.changeCoeff _ _ _ (h.changeCoeff _ _ _ (h.cyl _ _ hx))

theorem ReadLaw.lace_normal (h : k.ReadLaw) (p : Port A B)
    {x} (hx : k.Normal (b.r.tile A) f x) :
    k.Normal (b.r.tile B) f (k.lace b p x) where
  read := h.lace p hx.read
  bot hw := by rw [lace_apply, hx.bot hw, laceAt_bot]

namespace Peeler.Calculus

variable (h : P.Calculus)
include h

theorem lace (p : Port A B) {x y : k.Ink (b.r.tile A)} (he : P.Rel H x y) :
    P.Rel H (k.lace b p x) (k.lace b p y) := by
  obtain ⟨D, e, rfl⟩ := p.exists_gate
  simp only [lace_trans, lace_left, lace_gate]
  exact h.reframe (h.reframe (h.cyl he _) _ _) _ _

variable {C : R.Bundle} {x y : k.Ink C}
  {ι : Type*} {l : Filter ι} [l.NeBot] {u v : ι → k.Ink C}

/-- The peel relation is closed among reads, for convergence at any
common broad width. -/
theorem closed (hk : k.Generic) (hx : k.Read C f x) (hy : k.Read C g y)
    (he : ∀ᶠ i in l, k.Read C f (u i) ∧ k.Read C g (v i) ∧ P.Rel H (u i) (v i))
    {w : ℝ} (hw : f.mass < w) (hw' : g.mass < w)
    (hx' : Tendsto (fun i ↦ u i w) l (𝓝 (x w)))
    (hy' : Tendsto (fun i ↦ v i w) l (𝓝 (y w))) :
    P.Rel H x y := by
  apply h.approx
  intro ε hε
  obtain ⟨i, ⟨hu, hv, hi⟩, h₁, h₂⟩ := (he.and ((Metric.tendsto_nhds.mp hx' ε hε).and
    (Metric.tendsto_nhds.mp hy' ε hε))).exists
  refine ⟨u i, v i, hi, ?_⟩
  filter_upwards [eventually_gt_atTop f.mass, eventually_gt_atTop g.mass] with r hr hr'
  have aux (a b : k.Ecut C r) : gap a b ≤ dist a b := by
    rw [dist_eq_rdist]
    exact le_add_of_nonneg_right (gap_nonneg ..)
  refine ⟨(aux ..).trans ?_, (aux ..).trans ?_⟩
  · rw [hk.dist_read hx hu hr hw, dist_comm]; exact h₁.le
  · rw [hk.dist_read hv hy hr' hw']; exact h₂.le

end Peeler.Calculus
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
