module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Atoms.Reads
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Readings at all events, by rank completion
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open Shadow

variable {G : Ground} {k W : Type} [Field k] {P : Pool W}
  {A : Arena G} (d : Model k P) (s : Scores A d.R)
open Set Forms _root_.MeasureTheory
open scoped symmDiff

namespace Atoms

theorem prob_triangle (S T U : Set ℝ) :
    probability.real (S ∆ U) ≤ probability.real (S ∆ T) + probability.real (T ∆ U) :=
  measureReal_symmDiff_le _

variable {d}
theorem rank_triangle [s.Play d] (x y z : d.R) :
    s.rank (x-z) ≤ s.rank (x-y) + s.rank (y-z) := by
  simpa using s.rank_add (x-y) (y-z)

variable {s} {i : P.I} {a : ℕ → ℕ → d.R} (h : Atoms d s i a)
  {x y : d.R} {S T : Set ℝ}

/-- Rank limit of finite readings approximating the event. -/
def Approx (S : Set ℝ) (x : d.R) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ U u, h.Dyadic U u ∧ probability.real (S ∆ U) + s.rank (u-x) < ε

variable {h} [s.Play d]

theorem Approx.version (hr : h.Approx S x) (ht : h.Dyadic T y) :
    s.rank (y-x) ≤ probability.real (T ∆ S) := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨U,u,hu,hle⟩ := hr ε hε
  refine (rank_triangle s y u x).trans ?_
  linarith [ht.lip hu, prob_triangle T S U]

theorem Approx.unique (hr : h.Approx S x) (hr' : h.Approx S y) : x = y := by
  suffices hb : s.rank (x-y) ≤ 0 from sub_eq_zero.mp (s.rank_eq_zero.mp
    (hb.antisymm (s.rank_nonneg _)))
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨U,u,hu,hle⟩ := hr ε hε
  rw [zero_add]
  refine (rank_triangle s x u y).trans ?_
  rw [← neg_sub u x, s.rank_neg, add_comm]
  rw [symmDiff_comm] at hle
  exact (add_le_add (hr'.version hu) le_rfl).trans hle.le

theorem Approx.rank (hr : h.Approx S x) : s.rank x ≤ probability.real S := by
  simpa [s.rank_neg, symmDiff] using hr.version h.dyadic_empty

theorem Approx.compl (hr : h.Approx S x) : h.Approx Sᶜ (1-x) := by
  intro ε hε
  obtain ⟨U,u,hu,hle⟩ := hr ε hε
  refine ⟨_,_,hu.compl, ?_⟩
  rwa [compl_symmDiff_compl, show 1-u-(1-x) = -(u-x) by abel, s.rank_neg]

theorem Approx.inter (hr : h.Approx S x) (ht : h.Approx T y) :
    h.Approx (S ∩ T) (x*y) := by
  intro ε hε
  obtain ⟨U,u,hu,hle⟩ := hr _ (half_pos hε)
  obtain ⟨V,v,hv,hle'⟩ := ht _ (half_pos hε)
  refine ⟨_,_,hu.inter hv, ?_⟩
  have hprob : probability.real ((S ∩ T) ∆ (U ∩ V)) ≤
      probability.real (S ∆ U) + probability.real (T ∆ V) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rw [← compl_symmDiff_compl, compl_inter, compl_inter,
      ← compl_symmDiff_compl S U, ← compl_symmDiff_compl T V]
    exact Set.union_symmDiff_union_subset
  have htri := rank_triangle s (u*v) (x*v) (x*y)
  rw [← sub_mul, ← mul_sub] at htri
  linarith [s.mul.rank_left (u-x) v, s.mul.rank_right x (v-y)]

variable (h)

theorem dense (hS : MeasurableSet S) (ε : ℝ) (hε : 0 < ε) :
    ∃ U u, h.Dyadic U u ∧ probability.real (S ∆ U) < ε := by
  let B := {U | ∃ u, h.Dyadic U u}
  have halg : IsSetAlgebra B := by
    refine ⟨⟨_, h.dyadic_empty⟩, ?_, ?_⟩
    · rintro U ⟨u,hu⟩
      exact ⟨_, hu.compl⟩
    · rintro U V ⟨u,hu⟩ ⟨v,hv⟩
      rw [← compl_compl (U ∪ V), compl_union]
      exact ⟨_, (hu.compl.inter hv.compl).compl⟩
  have hd : probability.MeasureDense B := by
    apply Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite _ halg
    symm
    refine cell.generates ?_ (fun n j => ⟨_, h.dyadic_cell n j⟩)
      (fun _ hm hd => ⟨_, h.dyadic_disjoint hm hd⟩)
    rintro U ⟨u,hu⟩
    exact hu.measurable
  obtain ⟨U,⟨u,hu⟩,hlt⟩ := hd.approx S hS (measure_ne_top _ _) ε hε
  exact ⟨U,u,hu,ENNReal.toReal_lt_of_lt_ofReal hlt⟩

open Filter in
theorem exists_read (hc : d.CompleteWord s) (hS : MeasurableSet S) :
    ∃ x ∈ d.onWord {i}, s.Clear x ∧ h.Approx S x := by
  obtain ⟨e, _, he, he'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose U u hu hlt using fun n => h.dense hS _ (he n)
  have cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, s.rank (u m - u n) ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (he'.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ((hu m).lip (hu n)).trans ((prob_triangle _ S _).trans ?_)⟩
    rw [symmDiff_comm (U m)]
    exact (add_lt_add ((hlt m).trans (hN m hm)) ((hlt n).trans (hN n hn))).le.trans
      (add_halves ε).le
  obtain ⟨x,hmem,hst,hht,hr⟩ := hc _ _ u
    (fun n => ⟨(hu n).mem, (hu n).clear.strict, (hu n).clear.ht.le⟩) cauchy
  refine ⟨x,hmem,⟨hst.rat,hht.antisymm (s.height_nonneg hst.rat)⟩, fun ε hε => ?_⟩
  obtain ⟨n,hn⟩ := ((he'.add hr).eventually (gt_mem_nhds (show 0 + 0 < ε by simpa))).exists
  exact ⟨_,_,hu n,(add_lt_add_left (hlt n) _).trans hn⟩

end Atoms
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
