module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Restrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Localized
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pair

/-!
# Adding across bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

open TimeGroup _root_.MeasureTheory

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G] {E F : Set (TimeGroup G)}
variable {w : ℝ} {U V : (r.S B w).Cut}

open Set

lemma restrict_dial (le : C ≤ B) (age : C.age = B.age) (x : r.Splits B w U) :
    r.dial C w ((r.restrict B C w).push U) = (r.dial B w U).restrict (band C) := by
  have d := meas_band (G := G) C
  refine Measure.ext fun E e => ?_
  rw [Measure.restrict_apply e, h.reads x _ (e.inter d), h.reads (h.restrict_split le x) _ e]
  have k : r.mask C w (E ∩ band C) = r.mask C w E := by
    rw [h.inter _ _ e d, h.mask_band, inf_top_eq]
  rw [← k, (h.restrict_cleaves le x (e.inter d)).left]
  congr 1
  have t := (r.restrict B C w).gap_gc (U ⊓ r.mask B w (E ∩ band C)) ⊥
  rw [gap, gap, Mor.pull_bot, h.ker le age, inf_assoc,
    ← h.inter _ _ (e.inter d) d.compl, inter_assoc, inter_compl_self, inter_empty, h.empty,
    inf_bot_eq, inf_bot_eq, Sb.rk_bot, Sb.rk_bot, sub_zero, sub_zero] at t
  exact t

variable {D : Box L} (g : Fuse.Pair B C D)
include g

omit h [LengthComplete R.G] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
private lemma bands : band C ∪ band D = (band B : Set (TimeGroup G)) :=
  Set.ext fun z => by
    change z.1.toAdd ∈ C.band.region ∨ z.1.toAdd ∈ D.band.region
       ↔ z.1.toAdd ∈ B.band.region
    rw [← g.region, mem_union]

lemma ker_disjoint (w) : (r.restrict B C w).ker ⊓ (r.restrict B D w).ker = ⊥ := by
  rw [h.ker g.left g.left_age, h.ker g.right g.right_age,
    ← h.inter _ _ (meas_band C).compl (meas_band D).compl, ← compl_union, bands g,
    h.mask_outside]

variable (x : r.Splits B w U)
include x

local notation "y" => Mor.push (r.restrict B C w) U
local notation "z" => Mor.push (r.restrict B D w) U

lemma dial_add : r.dial B w U = r.dial C w y + r.dial D w z := by
  have dis : Disjoint (band C) (band D : Set (TimeGroup G)) :=
    disjoint_left.mpr fun {_} l r => disjoint_left.mp g.disjoint l r
  rw [h.restrict_dial g.left g.left_age x, h.restrict_dial g.right g.right_age x,
    ← Measure.restrict_union dis (meas_band D), bands g,
    Measure.restrict_eq_self_of_ae_mem (h.dial_band x)]

lemma M_add : r.M B w U = r.M C w y + r.M D w z := by
  rw [M, M, M, h.dial_add g x, integral_add_measure
    (h.integrable (h.restrict_split g.left x)) (h.integrable (h.restrict_split g.right x))]

lemma rk_add : rk U = rk y + rk z := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (rk_nonneg _) (add_nonneg (rk_nonneg _) (rk_nonneg _)),
    ENNReal.ofReal_add (rk_nonneg _) (rk_nonneg _), ← h.mass x,
    ← h.mass (h.restrict_split g.left x), ← h.mass (h.restrict_split g.right x),
    h.dial_add g x, Measure.add_apply]

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
