module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Plane
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Moment

/-!
# Calibrating and pouring
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Entangle Reactor Hull Spindle Var ED ED.Code Down _root_.MeasureTheory
open scoped Ac

open Mirror ED.Torsion

variable {M : ModeAlg} {w : Tree} {Λ : Type} [Fintype Λ] [MeasurableSpace Λ]
  [MeasurableSingletonClass Λ]
variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [LengthComplete C]
variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D] [LengthComplete D]
variable {I : Type} {x : I → C} {Z : D} {d : Diorama M Λ x Z}
  {V : UFrame I} {τ : BaseToll Λ}
variable {Ω : Type} [MeasurableSpace Ω] {row : Ω → LeafBox Λ w}
section
variable {μ : Measure Ω} {l : Ledger Λ Z} (m : MeasurePreserving row μ (l.measure w))
include m
omit [LengthComplete D]

omit [Fintype Λ] [MeasurableSingletonClass Λ] in
private lemma pull (f : LeafBox Λ w → ℝ) (h : Measurable f) :
    (∫ x, f (row x) ∂μ) = ∫ r, f r ∂(l.measure w) := by
  rw [← m.map_eq]
  exact (integral_map m.measurable.aemeasurable h.aestronglyMeasurable).symm

lemma calibrated {a} (c : l.Calibrated a τ) :
    Gram.Calibrated (a * Fintype.card w.pos) μ (LeafBox.g ∘ row) (LeafBox.T τ ∘ row) := by
  let v (j : w.pos → Λ) := ∑ i, LeafBox.ofToll (τ (j i))
  have mt : Measurable (LeafBox.T τ (w := w)) :=
    (measurable_of_finite v).comp measurable_fst
  have t i : Measurable (fun x : LeafBox Λ w ↦ x.T τ i) :=
    (measurable_pi_apply i).comp mt
  have g i : Measurable (fun x : LeafBox Λ w ↦ x.g i) :=
    (measurable_pi_apply i).comp measurable_rowg
  exact {
    meas_g := measurable_rowg.comp m.measurable
    meas_T := mt.comp m.measurable
    second_g i := (c.second w i).comp_measurePreserving m
    finite_T := (Set.finite_range v).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩)
    mean_g i := (pull m _ (g i)).trans (c.mean_g w i)
    mean_T i := (pull m _ (t i)).trans (c.mean_T w i)
    det := by
      simp only [Gram.form, one_mul]
      exact (pull m _ (((t _).mul (t _)).sub ((t _).pow_const _))).trans (c.dt w)
    covar i j := by
      rw [mul_comm a]
      exact (pull m _ ((g i).mul (t j))).trans (c.cov w i j)
  }

omit [Fintype Λ] [MeasurableSingletonClass Λ] in
private lemma same_cost (β) :
    l.cost β w = fun σ ↦ salaryCost μ β σ 1 (LeafBox.g ∘ row) := by
  funext σ
  rw [Ledger.cost, salaryCost, salaryCost]
  congr 1
  exact (pull m _ (((measurable_earn _).mul (measurable_earn _)).sub
    (measurable_const.mul ((measurable_earn _).pow_const _)))).symm

omit [Fintype Λ] [MeasurableSingletonClass Λ] in
private lemma prob [TensorMeasured D] (size : len D Z = 1) : IsProbabilityMeasure μ := by
  have size_w (w : Tree) : len D (w.eval Z) = 1 := by
    induction w with
    | leaf => exact size
    | pair a b i j =>
      change len D (a.eval Z ⊗ₒ b.eval Z) = 1
      rw [len_tObj, i, j, mul_one]
  constructor
  have q := m.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [Set.preimage_univ, Ledger.measure, Meter.measure_univ, Sb.rk_top, Sb.rk_bot] at q
  rw [q]
  change ENNReal.ofReal (len D (w.eval Z) - 0) = 1
  rw [size_w, sub_zero, ENNReal.ofReal_one]
end

variable [Space C] [Space D]
variable [Division] {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A} [F.Still] {r : Reel F Ω}
    {f : AF G D} {y : Lens f (A 0) (w.eval Z)}
    (hd : d.Valid V τ) (a : S.Illustration (F.m 0) d.s y) (hr : r.Valid)
    (record : Recorded y (d.l.meter w) r.m row)

variable [TorsionData] [Phases]
open scoped Classical

/-- To blend raw and marker scanners, it suffices to lift through each parcel lens. -/
def MapsBack [Space G]
    (r : Reel F Ω) (row : Ω → LeafBox Λ w)
    (y : Lens f (A 0) (w.eval Z))
    (b : ∀ j, Scanner w.channel (d.l.cell w j).obj) (τ : BaseToll Λ) : Prop :=
  let l := Prod.fst ∘ row
  ∀ j, Linear f ∧ S.Tints (fun a X ↦ Space.scalar X a) ∧
    ∀ z : Lens f (parcel r.m l j 0) (d.l.cell w j).obj,
      z.send y (route r.m l j) = (d.l.cell w j).incl →
      ∃ q, CopiesThrough (wordToll τ w j) f z.i.hom q (b j) ∧
        ∀ u, Full (keys u) →
          GeoPost (keys u) (wordToll τ w j) (Space.scalar _) q (pricing r.m l (reach u) j)

variable [Space G] [S.Tame] {b : ∀ j, Scanner w.channel (d.l.cell w j).obj}
    (back : MapsBack r row y b τ)
    (pre : ∀ i, Scanner w.channel (w.eval (x i)))
    (matchOK : Matching (wordToll τ w) (d.land w) pre
      (combine (merge (fun j ↦ (d.l.cell w j).incl)) b))
include hd a hr record back matchOK

private lemma windfall {u} (h : Full (keys (w := w) u)) :
    ∃ q, Matching (wordToll τ w) (d.land w) pre q ∧
      Hull.Rich (keys u) (wordToll τ w) r.m.measure (Prod.fst ∘ row) (LeafBox.g ∘ row)
        (r.read 1 u) (Space.scalar _) q (d.grand w).post := by
  let l := Prod.fst ∘ row
  have bin_meas (j) : MeasurableSet (bin l j) :=
    record.meas (measurable_fst (measurableSet_singleton j))
  choose z hz using fun j ↦ routed_lens y r.m l a.shell.exact (U := (d.l.cell w j)) (j := j)
    (record.cell (measurable_fst (measurableSet_singleton j)))
  choose q cq pq using fun j ↦ (back j).2.2 _ (hz j)
  refine ⟨combine (assemble y r.m l) q, ?_,
    G, inferInstance, _, assemble y r.m l, fun _ ↦ Space.scalar _, q,
    pricing r.m l (reach u), ?_, ?_, ?_, fun j ↦ pq j _ h, rfl⟩
  · have a' := matching_through (fun _ ↦ f) (fun j ↦ (z j).i.hom) _ cq matchOK
    rw [assemble_semble y _ _ a.shell.exact, show chute y r.m l =
      fun j ↦ (z j).i.hom ≫ₐ (d.l.cell w j).incl by funext j; rw [← hz, (z j).commute]]
    exact a'
  · rw [assemble_semble y _ _ a.shell.exact]
    exact semble_foil _ _ _ _ (chute_iso y _ _ bin_meas) (fun _ ↦ a.shell.exact)
      (fun j e ↦ by rw [(back j).1]; exact Space.nat ..)
  · exact fun j ↦ outlet_booth _ _ fun e ↦ (back j).2.1.good e _
  · exact fun c ↦
      (allowance hd.studio hd.ledger hd.cal (hd.salary w) a hr record u c).dispenses bin_meas

theorem windfall_paid [TensorMeasured D] [HullAPI] [ReactorAPI]
    (ci : V.CI)
    (seed : ∀ i u, Full (keys (w := w) u) →
      Seeded (keys u) (Space.scalar _) (pre i) ((d.grand w).pre i)) :
    r.Flush (LeafBox.ofToll ∘ τ) row := by
  have m : MeasurePreserving row r.m.measure (d.l.measure w) :=
    ⟨record.meas, record.map a.shell.toTightAF⟩
  have := prob m hd.studio.size
  have c := calibrated m hd.cal
  refine ⟨c, fun u hu ↦ ?_⟩
  have full := keys_full hu
  obtain ⟨q, matched, post⟩ := windfall hd a hr record back pre matchOK full
  have shows := hd.shows w
  rw [same_cost m] at shows
  have supply := HullAPI.supply full (word_symm hd.cal.symm) c
    (fun ω ↦ (toll_keys hu τ (row ω)).symm) ci shows (hd.lands w)
    (fun i ↦ seed i _ full) post matched
  exact supply.signed c (value_integrable hr _) (Filter.Eventually.of_forall (value_nonneg hr _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
