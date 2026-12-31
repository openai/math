module

public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain
public import OAI.NumberTheory.Langlands.Calibration.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookClean
import OAI.NumberTheory.Langlands.CastFee
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.DG.CalibrationPlay

/-! # Admission in a booked performance -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint

open DG Filter Calibration

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {I ι : Type} {L : Lab ι} {U : UFrame I} {B : Catalog U L} {d : ℕ}
    {P : Press B.C} [Stable (B.K P).pre]
    [Price.InitialAPI] [BookLaw] [BUP.Law] [Law.Calc] [Law.EnvelopeAPI]
    (h : B.InPrint d P) (sc : ∀ᶠ i in U.f, B.scale i = 1)
    {s : ∀ i, Performance (B.C i) N}

include h sc

lemma sample (g : ∀ᶠ i in U.f, (B.A i).Festive (s i)) :
    ∃ t, (B.print P).Festive t ∧
      Nonempty ((B.K P).SeriesMove (fun i => (s i).action) t.action) := by
  let := h.stock.ci
  obtain ⟨k⟩ := (safe_festive h g).cast h.valid
  refine ⟨k.endgame,⟨⟨⟨k.endgame.actionShift⟩,
    k.seriesMove.uniform h.valid h.thin (g.mono fun _ t => t.regular.uniform)⟩,
    ?_,factor_cast h g k.seriesMove⟩,⟨k.seriesMove⟩⟩
  intro z hz
  obtain ⟨_,o,w⟩ := h.stock.clean sc (L.tube_subset_ctube hz)
  rw [o.price hz h]
  apply Lit.delayed (o.matched hz h) k.seriesMove
  exact (w.and g).mono fun i ⟨a,b⟩ => a _ fun _ j => b.lit j

lemma admits {t : Performance (B.K P).cat N}
    (m : (B.K P).SeriesMove (fun i => (s i).action) t.action)
    (g : ∀ᶠ i in U.f, ∀ z ∈ (B.M i).tube, Dyed (s i).action ((B.A i).P.price z))
    {q} (c : B.Cash q) (a : ∀ᶠ i in U.f, q i ∈ (B.A i).curtain (s i)) :
    Admits t.action ((B.print P).P.price L.base) ((B.K P).take q) := by
  let := h.stock.ci
  obtain ⟨r,l⟩ := c.paid
  have hz := L.base_mem
  obtain ⟨_,o,w⟩ := h.stock.clean sc (L.tube_subset_ctube hz)
  rw [o.price hz h]
  apply Admits.delayed (z := q) (k := r) (o.matched hz h) m
  · filter_upwards [g,a,w] with i u k v
    exact v _ fun _ hz => ⟨u _ hz,k _ hz⟩
  · filter_upwards [l,o.fare] with i b e X
    have t := b X
    rw [e] at t
    exact t
  · exact fun _ _ => (c.take_isCharge h).iso
  · exact (c.summable h).tendsto h.valid

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint
