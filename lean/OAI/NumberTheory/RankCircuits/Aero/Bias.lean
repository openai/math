module

public import OAI.NumberTheory.RankCircuits.Aero.Script
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Controls

/-! # Script drift and format -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


lemma drift_affine (t : ℝ) (b : Band) (m : ℝ) (o : Pick n) :
    drift t b m o = units o * Real.log t + drift 1 b m o := by
  simp [drift]
  ring

lemma batch_drift (b : Band) {m d} (hd : 0 ≤ d) (o : Pick n)
    (he : o = none → d = 0) :
    ∃ C, ∀ t, 1 ≤ t → mass (Batch n (d*t)) ≤ C + drift t b m o := by
  cases o
  · rw [he rfl]
    exact ⟨0,fun t _ => by simp [mass,drift,tick,cutP,cutM,units]⟩
  rename_i j
  refine ⟨n * Real.log (d+1) - drift 1 b m (some j),fun t ht => (mass_batch hd ht).trans ?_⟩
  rw [drift_affine t]
  simp only [units,Option.elim]
  linarith


lemma mass_layout {J X : Type} [Fintype J] [Finite X] [Nonempty X] (L : Layout J X) :
    mass X ≤ ∑ j, mass (L.Leg j) := by
  rw [← mass_pi]
  exact mass_inj ⟨fun x j => L.coord j x, fun _ _ e => L.separate (fun j =>
    (L.coord_eq_iff ..).mp (congrFun e j))⟩

namespace Truss

instance [Nonempty α] {T : Truss K α} (s : Script T n) : Nonempty s.X :=
  ⟨T.tag (Classical.arbitrary _),0⟩

structure Election (T : Truss K α) (n : ℕ) where
  M : Mesh
  o : T.I → Pick n

namespace Election
variable {T : Truss K α} (e : Election T n)

def script (t : ℝ) : Script T n := ⟨e.M,e.o,t⟩
def gap (i) := e.M.span (T.band i) (T.read i)

/-- Debit gradient per unit *outward* displacement. -/
def grade (t : ℝ) : T.Leg → ℝ :=
  Sum.elim (fun _ => 0) (fun i =>
    let j := Sum.elim id id i
    drift t (T.band j) (e.gap j) (e.o j))

lemma grade_affine (d : T.Leg) : ∃ k, ∀ t, e.grade t d = k * Real.log t + e.grade 1 d := by
  cases d
  · exact ⟨0,by simp [grade]⟩
  · exact ⟨_,fun t => drift_affine ..⟩

variable [Finite α] [Nonempty α]

lemma leg_record (t : ℝ) (r : T.R) :
    mass ((e.script t).layout.Leg (.inl r)) ≤ mass (Leaf r n) :=
  Geo.leg_vol_le _ _ (fun x => x.1 r) (by simp [Script.layout,pair])


lemma leg_grade (d : T.Leg) :
    ∃ C, ∀ t, 1 ≤ t → mass ((e.script t).layout.Leg d) ≤ C + e.grade t d := by
  rcases d with r | i | i
  · exact ⟨_,fun _ _ => by rw [show e.grade _ _ = 0 from rfl,add_zero]; exact e.leg_record ..⟩
  · obtain ⟨C,hC⟩ := batch_drift (m:=e.gap i) (T.band i)
      (cutP_nn (e.M.span_pos (T.band i) (T.read i)).le (e.o i)) (e.o i)
      (by intro h; rw [h]; rfl)
    exact ⟨C,fun t ht => le_trans (Geo.leg_vol_le _ _ (fun x => (x.2 i).1)
      (by simp [Script.layout,pair])) (hC t ht)⟩
  · obtain ⟨C,hC⟩ := batch_drift (m:=e.gap i) (T.band i)
      (cutM_nn (e.M.span_pos (T.band i) (T.read i)).le (e.o i)) (e.o i)
      (by intro h; rw [h]; rfl)
    exact ⟨C,fun t ht => le_trans (Geo.leg_vol_le _ _ (fun x => (x.2 i).2)
      (by simp [Script.layout,pair])) (hC t ht)⟩


lemma format : ∃ C, ∀ᶠ t : ℕ in atTop,
    mass (e.script t).X ≤ C * Real.log t := by
  choose k hk using e.grade_affine
  choose C hC using e.leg_grade
  refine ⟨∑ d, (k d + |C d + e.grade 1 d|), ?_⟩
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with t ht hh
  change 1 ≤ Real.log (t:ℝ) at hh
  refine (mass_layout (e.script t).layout).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun d _ => (hC d _ (by exact_mod_cast ht)).trans ?_)
  rw [hk d,add_mul,add_left_comm]
  exact add_le_add le_rfl ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hh))
