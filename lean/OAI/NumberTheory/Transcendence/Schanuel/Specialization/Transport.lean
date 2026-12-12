module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.IntegerMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Stability
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscOperations

/-!
# Transport of relations along framed arcs

The boundary relation `Early` is preserved by strict images and preimages. The center relation
`Late` is preserved by strict images. For a transverse arc, disc interpolation passes from
`Early` to `Late` at the center.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Variation Filter Topology

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev path (x : s.Tests) (i : s.f.I) : ℂ :=
  Phase.z (s.S.height i) (x.2 i)

lemma punct (x : s.Tests) : Punct s.S (s.path x) where
  tends := PathTransport.tendsto_phase s.f.tendsto _ _
  radius := .of_forall fun _ => Phase.le_norm_z (s.w.S_pos _).le _

lemma low (x : s.Tests) : s.S.Low (seqGerm s.f.V (s.path x)) := by
  refine (s.S.low_seqGerm _).mpr ⟨4 / 5, by norm_num, .of_forall fun i => ?_⟩
  rw [show -(4 / 5) * s.S.height i = -(4 * s.S.height i / 5) by ring]
  exact Phase.norm_z_le (s.w.S_pos _).le _

def Early (A : s.Transport I) (G : Frame I ℂ) (a : Arc I) : Prop :=
  s.Eligible s.pp.boundary A (fun x => alongArc s.f.V G a (s.path x))

def Late (A : s.Transport I) (G F : Frame I ℂ) : Prop :=
  s.Eligible s.pp.center.toPP A (fun _ => still s.f.V G F)

variable {A : s.Transport I} {B : s.Transport J} {M : Matrix J I ℤ}
variable {G : Frame I ℂ} {H : Frame J ℂ}
variable {a : Arc I} {b : Arc J}

lemma early_push (hc : s.Compatible A B M)
    (ra : Ready N G a) (rb : Ready N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Surj b (M.map Int.cast))
    (ha : s.Early A G a) : s.Early B H b :=
  s.eligible_push s.pp.boundary hc
    (fun x => ra.tame (s.punct x).tends) (fun x => rb.tame (s.punct x).tends)
    (fun x => surj_alongArc ra.weighs rb.weighs hd hs (s.punct x)) ha

lemma early_pull (hc : s.Compatible A B M)
    (ra : Ready N G a) (rb : Ready N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Inj b (M.map Int.cast))
    (hb : s.Early B H b) : s.Early A G a :=
  s.eligible_pull s.pp.boundary hc
    (fun x => ra.tame (s.punct x).tends) (fun x => rb.tame (s.punct x).tends)
    (fun x => inj_alongArc ra.weighs rb.weighs hd hs (s.punct x)) hb

lemma late_push {a : Frame I ℂ} {b : Frame J ℂ}
    (hc : s.Compatible A B M)
    (ra : SetUp N G a) (rb : SetUp N H b)
    (hd : G.Central H (M.map Int.cast)) (hs : a.Surj b (M.map Int.cast))
    (ha : s.Late A G a) : s.Late B H b :=
  s.eligible_push s.pp.center.toPP hc
    (fun _ => ra.tame) (fun _ => rb.tame)
    (fun _ => surj_still ra.weighs rb.weighs hd hs) ha

lemma stable (v : p.P) {x y : Profile s.f.V I} (h : Stable s.K s.S N x y) :
    s.display v A x = s.display v A y := by
  unfold display
  apply congrArg
  exact le_antisymm ((s.m v).le h.tame h.tame' h.arrow)
    ((s.m v).le h.tame' h.tame h.arrow')

lemma specialize_arc (ra : Ready N G a) (ht : a.Transverse)
    (ha : s.Early A G a) : s.Late A G (a.atPt 0) := by
  let r (i) : ℂ := outer (s.S.height i)
  have hr : Tendsto r s.f.V (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using!
      (PathTransport.tendsto_outer.comp s.S.grows).ofReal
  let slideDisc (z : DiscPoints s.f.I) := alongArc s.f.V G a (fun i => r i * z i)
  have he : slideDisc 0 = still s.f.V G (a.atPt 0) := by
    simp [slideDisc, alongArc_const]
  unfold Late Eligible
  rw [← he]
  refine specialize_discs ⟨_, p.k_grows.comp s.f.tendsto⟩ s.pp (s.wire I)
    (fun v z => s.display v A (slideDisc z)) ?_ ?_ ha
  · intro v
    exact ((s.m v).disc
      (lit_alongArc s.K.dial ra.weighs ht ra.boundG ra.boundF hr)).relabel (s.route_iso v A)
  · intro v z hz
    rw [he]
    refine s.stable v (ra.still (s.m v).midscale (tends_zoom hr z) ?_)
    refine (s.K.tiny_seqGerm _).mpr fun c _ => ?_
    filter_upwards [hz c, (Metric.tendsto_nhds.mp hr) 1 one_pos] with i hi hri
    rw [dist_zero_right] at hri
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hri.le).trans hi

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem
