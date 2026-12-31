module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trials.Encode

/-!
# Realization of strip meters: interface and naturality

Scalar families are supplied upstream as signed threshold readings. To recover
a slot tape one needs their joint label and law. `Stamp` records that the
partial meter on a strip recovers all signed thresholds. It is unique and
natural even under merely monotone rank-scaling transport.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ProbabilityTheory
open scoped NNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

namespace Trials

open Samples MeasurableSpace

def ray (i : Index) (b : Bool) (t : ℝ) : Set Raw :=
  {w | t ≤ sign b * w i}

theorem ray_meas (i b t) : MeasurableSet (ray i b t) :=
  measurable_const.mul (measurable_pi_apply i) measurableSet_Ici

def rays : Set (Set Raw) := {s | ∃ i t, ray i false t = s}

theorem rays_gen : generateFrom rays = (inferInstance : MeasurableSpace Raw) := by
  apply le_antisymm
  · exact generateFrom_le (by rintro _ ⟨i,t,rfl⟩; exact ray_meas ..)
  · change Measurable[generateFrom rays] (id : Raw → Raw)
    refine (@measurable_pi_iff _ _ _ (generateFrom rays) _ _).mpr fun i => measurable_of_Ici (fun t => ?_)
    exact measurableSet_generateFrom (show ∃ j u, ray j false u = _ from
      ⟨i,t,by ext; simp [ray, sign]⟩)

theorem ray_ae (i t) : (ray i false t)ᶜ =ᵐ[iid Index 2] ray i true (-t) := by
  let : NullSingletonClass (gaussianReal 0 2) := nullSingletonClass_gaussianReal (by norm_num)
  have h : ∀ᵐ x ∂(gaussianReal 0 2), x ≠ t := by simp [ae_iff]
  filter_upwards [(eval_iid i).quasiMeasurePreserving.ae h] with w hw
  apply propext
  change w ∈ (ray i false t)ᶜ ↔ w ∈ ray i true (-t)
  simp [ray, sign, lt_iff_le_and_ne, hw]

variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

structure Stamp {x : A} (X : IntervalStrip x) (m : PMeter A Raw) : Prop where
  carrier : m.carrier = x
  law : m.law = iid Index 2
  cell (i b t) : m.cell (ray i b t) = test X i b t

variable {x : A} {X : IntervalStrip x} {m : PMeter A Raw}

theorem Stamp.compl (h : Stamp X m) (i t) :
    m.cell (ray i false t)ᶜ = test X i true (-t) := by
  rw [← h.cell, m.cell_eq_iff (ray_meas ..).compl (ray_meas ..), ← m.ae_law, h.law]
  exact ray_ae ..

theorem Stamp.mono {y : A} {Y : IntervalStrip y} {n : PMeter A Raw}
    (h : Stamp X m) (k : Stamp Y n) (le : x ≤ y)
    (cells : ∀ i b t, test X i b t ≤ test Y i b t) : m ≤ n := by
  refine PMeter.le_of_generateFrom rays_gen (by rwa [h.carrier, k.carrier]) ?_
  rintro _ ⟨i,t,rfl⟩
  rw [h.cell, k.cell, h.compl, k.compl]
  exact ⟨cells .., cells ..⟩

theorem Stamp.unique {n : PMeter A Raw} (h : Stamp X m) (k : Stamp X n) : m = n :=
  le_antisymm (h.mono k le_rfl fun _ _ _ => le_rfl) (k.mono h le_rfl fun _ _ _ => le_rfl)

theorem Stamp.transport {B : Type} [CompleteLattice B] [Ranked B] [CutOK B]
    {y : B} {Y : IntervalStrip y} {n : PMeter B Raw}
    (h : Stamp X m) (k : Stamp Y n) {f : A → B} (hf : Monotone f)
    (bot : f ⊥ = ⊥) (top : f x = y)
    (base : ∀ i b t, f (test X i b t) = test Y i b t)
    (c : ℝ) (scale : ∀ a ≤ x, rk (f a) - rk (⊥ : B) = c * (rk a - rk (⊥ : A))) (s : Set Raw) :
    f (m.cell s) = n.cell s := by
  by_cases hs : MeasurableSet s
  swap
  · rw [m.cell_not_meas hs, n.cell_not_meas hs, bot]
  let := Ranked.metricSpace B
  have : OrderClosedTopology B := RankMetric.orderClosedTopology B
  have he {t : Set Raw} (ht : MeasurableSet t) : rk (f (m.cell t)) = rk (n.cell t) := by
    apply sub_left_inj (a := rk (⊥ : B)) |>.mp
    rw [scale _ (h.carrier ▸ m.cell_le _), m.rk_cell ht, n.rk_cell ht, h.law, k.law,
      h.carrier, k.carrier, ← top, scale _ le_rfl, mul_assoc]
  let P t := f (m.cell t) = n.cell t
  refine (Meter.event_induction rays_gen (fun t => P t ∧ P tᶜ) ?_ ?_ ?_ ?_ ?_ s hs).1
  · rintro _ ⟨i,t,rfl⟩
    simp only [P, h.cell, k.cell, h.compl, k.compl, base, and_self]
  · simp [P, bot, h.carrier, k.carrier, top]
  · intro t _ ht
    simpa using ht.symm
  · rintro a b ha hb ⟨ea,ea'⟩ ⟨eb,eb'⟩
    unfold P at *
    constructor
    · refine (eq_of_le_of_rk_ge ?_ (he (ha.union hb)).le).symm
      rw [m.cell_union ha hb, n.cell_union ha hb, ← ea, ← eb]
      exact sup_le (hf le_sup_left) (hf le_sup_right)
    · refine eq_of_le_of_rk_ge ?_ (he (ha.union hb).compl).ge
      rw [compl_union, m.cell_inter ha.compl hb.compl, n.cell_inter ha.compl hb.compl, ← ea', ← eb']
      exact le_inf (hf inf_le_left) (hf inf_le_right)
  · intro u hu hm ih
    have hs := MeasurableSet.iUnion hu
    have ht := n.tendsto_cell_iUnion hu hm
    constructor
    · refine (eq_of_le_of_rk_ge (le_of_tendsto' ht ?_) (he hs).le).symm
      intro i
      exact (ih i).1.ge.trans (hf (m.cell_mono (hu i) hs (subset_iUnion _ _)))
    · refine eq_of_le_of_rk_ge (ge_of_tendsto' (n.tendsto_cell_compl hu hs ht) ?_) (he hs.compl).ge
      intro i
      exact (hf (m.cell_mono hs.compl (hu i).compl
        (compl_subset_compl.mpr (subset_iUnion _ _)))).trans (ih i).2.le

open Classical in
def raw (X : IntervalStrip x) : PMeter A Raw :=
  if h : ∃ m, Stamp X m then h.choose else ⊥

def mark (X : IntervalStrip x) : PMeter A Trial :=
  (raw X).map encode encode_meas

/-- Local input from the Gaussian realization argument. -/
structure StampResult : Prop where
  one {A : Type} [CompleteLattice A] [Ranked A] [CutOK A] {x : A} {X : IntervalStrip x} :
    Standard X → ∃ m, Stamp X m
  two {A : Type} [CompleteLattice A] [Ranked A] [CutOK A] {x : A}
      {X Y : IntervalStrip x} {ρ : ℂ} :
    Standard X → Standard Y → Coupling ρ X Y → ‖ρ‖ ≤ 1 →
      ∃ p : PMeter A (Raw × Raw), Stamp X p.fst ∧ Stamp Y p.snd ∧ Mixed p.law Prod.fst Prod.snd ρ

namespace StampResult

variable (s : StampResult)
include s

theorem stamp (h : Standard X) : Stamp X (raw X) := by
  rw [raw, dite_eq_left (s.one h)]
  exact (s.one h).choose_spec

theorem carrier (h : Standard X) : (mark X).carrier = x := by
  rw [mark, PMeter.carrier_map, (s.stamp h).carrier]

theorem law (h : Standard X) : (mark X).law = σ := by
  rw [mark, PMeter.law_map, (s.stamp h).law]
  rfl

theorem mono {y : A} {Y : IntervalStrip y}
    (h : Standard X) (k : Standard Y) (le : x ≤ y)
    (cells : ∀ i b t, test X i b t ≤ test Y i b t) : mark X ≤ mark Y :=
  PMeter.map_mono ((s.stamp h).mono (s.stamp k) le cells) _ _

theorem transport {B : Type} [CompleteLattice B] [Ranked B] [CutOK B]
    {y : B} {Y : IntervalStrip y}
    (h : Standard X) (k : Standard Y) {f : A → B} (hf : Monotone f)
    (bot : f ⊥ = ⊥) (top : f x = y)
    (base : ∀ i b t, f (test X i b t) = test Y i b t)
    (c : ℝ) (scale : ∀ a ≤ x, rk (f a) - rk (⊥ : B) = c * (rk a - rk (⊥ : A))) (u : Set Trial) :
    f ((mark X).cell u) = (mark Y).cell u := by
  by_cases hu : MeasurableSet u
  · rw [mark, mark, PMeter.cell_map _ hu, PMeter.cell_map _ hu]
    exact (s.stamp h).transport (s.stamp k) hf bot top base c scale _
  · rw [PMeter.cell_not_meas _ hu, PMeter.cell_not_meas _ hu, bot]

theorem fits {Y : IntervalStrip x} {ρ : ℂ} {z : A} {Z : IntervalStrip z}
    (hx : Standard X) (hy : Standard Y) (hz : Standard Z) (hc : Coupling ρ X Y)
    (hb : ‖ρ‖ ≤ 1) (le : x ≤ z) (cells : ∀ i b t, test Y i b t ≤ test Z i b t) :
    (mark X).Fits (mark Z) ∧ Calibre ((mark X).pair (mark Z)).law products ρ 6 := by
  obtain ⟨p, h, k, hm⟩ := s.two hx hy hc hb
  have he := h.unique (s.stamp hx)
  have hs := k.mono (s.stamp hz) le cells
  have hf : (raw X).Fits (raw Z) := ⟨p, he, hs⟩
  refine ⟨(hf.map_left _ _).map_right _ _, ?_⟩
  rw [mark, mark, hf.pair_map, PMeter.law_map, PMeter.pair_unique he hs]
  exact hm.calibre hb

end StampResult
end Trials
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
