module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.MaskOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Cost at the width edge

Some general lemmas used in the socket and in P7.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections _root_.MeasureTheory Filter
open scoped Topology

namespace Seat

variable {R : Arith} {K : Sky} {k : Seat R K} {C : R.Bundle}
  {f g : Profile K.G} {x y : k.Ink C} {w : ℝ}

section
variable (k) (C : R.Bundle) (f : Profile K.G)

theorem ht_ne_bot (w : ℝ) (X : k.Ecut C w) : k.ht C w X ≠ ⊥ := by
  simp [ht]

theorem xi_ne_bot (x : k.Ink C) : k.xi C f x ≠ ⊥ := by
  rw [xi, sub_eq_add_neg, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.mpr ⟨ht_ne_bot _ _ _ _, EReal.coe_ne_bot _⟩

theorem edge_ne_bot (x : k.Ink C) : k.edge C f x ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨xi_ne_bot _ _ _ _, EReal.coe_ne_bot _⟩

end

theorem Valid.ht_nonneg [Arith.NeutralTensor R] (h : k.Valid) (hC : C.Neutral)
    (hw : 0 ≤ w) (X : k.Ecut C w) : 0 ≤ k.ht C w X :=
  EReal.neg_nonneg.mpr (((h.phase.tape.neutral hw).tensor hC).nonpos _)

private theorem moment_congr (e : f =ᵐ[K.κ] g) : f.moment = g.moment :=
  integral_congr_ae (e.mono fun _ h ↦ congrArg (_ * ·) h)

theorem ReadLaw.xi_congr (h : k.ReadLaw) (hx : k.Read C f x) (hy : k.Read C f y)
    (hw : f.mass < w) (e : x w = y w) :
    k.xi C f x = k.xi C f y := by
  dsimp only [xi]
  rw [moment_congr (h.occ_congr hx hy hw e),
    (h.read_eq_iff hx hy hw (lt_add_one _)).mp e]

theorem ReadLaw.xi_same (h : k.ReadLaw) (hx : k.Read C f x) (hy : k.Read C f y)
    (e : k.Same C x y) : k.xi C f x = k.xi C f y := by
  obtain ⟨_, he, hw⟩ := (e.and (eventually_gt_atTop f.mass)).exists
  exact h.xi_congr hx hy hw he

theorem Laws.xi_widen (h : k.Laws) (hC : C.Neutral) (hf : K.Regular f)
    (m : f ≤ᵐ[K.κ] g) (hx : k.Read C f x) :
    k.xi C g x = k.xi C f x := by
  rw [xi]
  rw [moment_congr (h.occ_widen m hx),
    h.affine _ hC hf hx ((mass_le m).trans_lt (lt_add_one _)), EReal.add_sub_cancel_right]

theorem HeightLaw.ht_tendsto_edge (h : k.HeightLaw) (hC : C.Neutral)
    (hf : K.Regular f) (hx : k.Read C f x) :
    Tendsto (fun w ↦ k.ht C w (x w)) (𝓝[>] f.mass) (𝓝 (k.edge C f x)) := by
  let p (w) : EReal × EReal := (k.xi C f x, ↑(w * (k.occ C f x).moment : ℝ))
  have hp : Continuous p :=
    continuous_const.prodMk (continuous_coe_real_ereal.comp (continuous_id.mul continuous_const))
  have hr := EReal.continuousAt_add (p := p f.mass) (.inr (EReal.coe_ne_bot _))
    (.inr (EReal.coe_ne_top _))
  exact (hr.tendsto.comp ((hp.tendsto _).mono_left nhdsWithin_le_nhds)).congr'
    (eventually_mem_nhdsWithin.mono fun _ hw ↦ (h.affine _ hC hf hx hw).symm)

theorem Laws.edge_nonneg [Arith.NeutralTensor R] (h : k.Laws) (hC : C.Neutral)
    (hf : K.Regular f) (hx : k.Read C f x) : 0 ≤ k.edge C f x :=
  ge_of_tendsto (h.ht_tendsto_edge hC hf hx) (eventually_mem_nhdsWithin.mono fun _ hw ↦
    h.ht_nonneg hC ((Side.low.mass_nonneg f).trans (le_of_lt hw)) _)

end Seat
end OAI.NumberTheory.Langlands.GaloisReciprocity
