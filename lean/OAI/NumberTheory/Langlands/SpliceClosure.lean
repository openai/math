module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.NaturalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.EN.Splice.SpliceBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Splicing compression -/

public section

namespace OAI.NumberTheory.Langlands.EN.Splice

open LatticeModifications.Compression _root_.Filter

variable {G H K : Geo finiteKit} (p : Splice G H K)

section Joint

variable [ActAPI] {A N M : Lab finiteKit}

lemma rays_joint :
    p.Rays (joint G A N M) (joint H A N M) (joint K A N M) := by
  intro _ ht
  simp only [ActAPI.joint_spec _ _ _ _ ht, join_tens, join_anchor, join_zero]

variable (x : State G ((A.prod N).prod M)) (y : State H ((A.prod N).prod M))

lemma join_joint {t : ℝ} (ht : 0 ≤ t) :
    p.join ((joint G A N M).ray x t) ((joint H A N M).ray y t) =
      (joint K A N M).ray (p.join x y) t :=
  p.rays_joint.join x y ht

lemma join_extract {T : ℝ} (ht : 0 ≤ T) :
    p.join (extract T x) (extract T y) = extract T (p.join x y) := by
  unfold extract
  rw [← join_joint _ _ _ (by positivity), split_join]

lemma deficit_join (T : ℝ) :
    deficit T (p.join x y) = deficit T x + deficit T y := by
  unfold deficit
  rw [p.rate_sum, p.rays_joint.busemann]; ring

end Joint

variable {ι B : Type} [AddCommGroup B] {M : Lab finiteKit} {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D} {w v r T : ℝ}
  {x : State G D.lab} {y : State H D.lab}
  (hx : OK w m J T x) (hy : OK v m J T y) (h : Good K r)
include hx hy h

lemma ok_join : OK r m J T (p.join x y) :=
  ⟨h, hx.msg, hx.mark, (caps_join ..).mpr ⟨hx.caps, hy.caps⟩⟩

variable [Fintype ι] [Finite B] [FiniteAPI]

lemma join_signal {a : Catalyst ι B} {L : ML ι B} (ha : a.Covers L J) :
    p.join (a.signal J T x) (a.signal J T y) = a.signal J T (p.join x y) := by
  have laws := FiniteAPI.covers hx.mark ha
  obtain ⟨_, _, e, he⟩ := laws.chart
  apply push_injective e
  rw [← join_push, laws.signal he hx.good hx.caps, laws.signal he hy.good hy.caps,
    laws.signal he h (p.ok_join hx hy h).caps, join_tens, join_anchor, join_tens, join_zero]

variable [ThermalNaturalAPI]

lemma join_stage {s : Stage ι B} (hs : s.Valid m J) :
    p.join (s.input m J T x) (s.input m J T y) = s.input m J T (p.join x y) := by
  unfold Stage.input
  rw [join_push, join_tens, p.join_signal hx hy h hs.covers,
    (ThermalNaturalAPI.splice p hx.good hy.good h).state _ _ hx.nonneg]

lemma join_trial {t : Trial ι B M} {ε} (ht : t.Good m J ε) :
    p.join (t.input m J T x) (t.input m J T y) = t.input m J T (p.join x y) :=
  p.join_stage
    ⟨hx.good, t.msg_valid hx.msg, t.mark_valid hx.mark, hx.caps⟩
    ⟨hy.good, t.msg_valid hy.msg, t.mark_valid hy.mark, hy.caps⟩ h ht.valid

variable [ActAPI]

lemma join_compress [ReadAPI] [RealAPI] :
    p.join (compress m J T x) (compress m J T y) = compress m J T (p.join x y) := by
  have := trials_neBot hx.msg hx.mark
  refine tendsto_nhds_unique_of_eventuallyEq (p.tendsto_join hx.y.converges hy.y.converges)
    (p.ok_join hx hy h).y.converges ?_
  filter_upwards [eventually_good zero_lt_one] with t ht
  rw [join_extract _ _ _ hx.nonneg, p.join_trial hx hy h ht]

lemma cost_join [RayAPI] :
    cost m J T (p.join x y) = cost m J T x + cost m J T y := by
  have := trials_neBot hx.msg hx.mark
  refine tendsto_nhds_unique_of_eventuallyEq
    (p.ok_join hx hy h).calib.converges
    (hx.calib.converges.add hy.calib.converges) ?_
  filter_upwards [eventually_good zero_lt_one] with t ht
  rw [← p.join_trial hx hy h ht, deficit_join]

end OAI.NumberTheory.Langlands.EN.Splice

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

/-- Splicing API closure. -/
theorem spliceAPI [FiniteAPI] [ThermalNaturalAPI] [ActAPI]
    [ReadAPI] [RealAPI] [RayAPI] : SpliceAPI :=
  ⟨fun p => fun hx hy h =>
    ⟨p.ok_join hx hy h, (p.join_compress hx hy h).symm, p.cost_join hx hy h⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
