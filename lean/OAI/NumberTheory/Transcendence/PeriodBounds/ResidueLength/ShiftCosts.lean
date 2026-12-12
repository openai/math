module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Recentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-!
# Recentering and hole costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RecenteringSystem

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open SurfaceMetric SurfaceEnergy Filter
open scoped NNReal unitInterval Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
  {ι : Type} [Finite ι] {P : ι → Port S} (hp : Legal P)
include hp

variable [Digit] {B : RecenteringSystem}
  [∀ A, DiskSpace (B.Late A)] [∀ A, Nonempty (B.Late A)] [∀ A, PureSpace (B.Late A)]
  [Spring.{1,1}] [Charge.{1}] [SweepEstimates.{0,1}] {R V : B.Reg}

omit [Digit] [Charge.{1}] [SweepEstimates.{0,1}] in
lemma toll {X Y : Type 1}
    [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
    [MetricSpace Y] [Space Y] [WSpace Y] [CompleteSpace Y] [DiskSpace Y] [Nonempty Y] [PureSpace Y]
    {f : X → Y} (h : WMap f) (hf : Isometry f) (x : ι → X) :
    fee P (fun i => f (x i)) = fee P x := by
  simpa [Function.comp_def] using Spring.scale h (r := 1) (fun _ _ => by rw [hf.dist_eq, one_mul]) hp x

omit [Charge.{1}] [SweepEstimates.{0,1}] in
lemma fee_pad (x : ι → B.Late R) (b : B.Late V) :
    fee P (fun i => x i ⊠ b) = fee P x :=
  toll hp (Mount.pack_fixed b) (isometry_pack_right b) x

omit [Charge.{1}] in
private lemma toll_lsc (x : ι → B.Late R) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧
    ∀ {V} (b : B.Late V) (y : ι → B.Late (R ◇ V)), (∀ i, dist (x i ⊠ b) (y i) < δ) →
      fee P x ≤ fee P y + ε := by
  by_contra! h
  obtain ⟨d, _, dp, d0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose V b y hxy gap using fun i => h (d i) (dp i)
  let w (n : ℕ) (i : ι) := x i ⊠ b n
  let a : B.Late R := Classical.ofNonempty
  let o (n : ℕ) := a ⊠ b n
  let u := hyperfilter ℕ
  have hn (i : ι) : UL.Near u (fun n => w n i) o :=
    ⟨_, Eventually.of_forall fun n => (dist_pack_right (x i) a (b n)).le⟩
  let z i := (hn i).pt
  have hz := (SweepEstimates.up u o).fee_lim (agrees_free u o) hp (a := w) (b := z)
    (fun i => (hn i).lim_pt)
  have hy := (SweepEstimates.up u o).fee_lim (agrees_free u o) hp (a := y) (b := z)
    (fun i => (hn i).lim_pt.congr_dist <|
      squeeze_zero (fun _ => dist_nonneg) (fun n => (hxy n i).le)
        (d0.mono_left Nat.hyperfilter_le_atTop))
  have h := le_of_tendsto_of_tendsto' (hy.add_const ε) hz
    (fun n => (gap n).le.trans_eq (fee_pad hp x (b n)).symm)
  exact (lt_add_of_pos_right _ he).not_ge h

lemma toll_skim (b : B.Late V) (x : ι → B.Late (R ◇ V)) :
    fee P (fun i => (skim ⟨V, b, x i⟩ : B.Late R)) ≤ fee P x := by
  let t : Tide B.Late ι := {
    cost := fee P
    pad := fee_pad hp
    gate := fun a g => toll hp (PreservesInterpolation.wMap_run g) (isometry_run g) a
    convex := fun a b => ((Charge.for_fee hp _).convex a b halfTime).trans (by
      rw [coe_halfTime]
      linarith [le_max_left (fee P a) (fee P b), le_max_right (fee P a) (fee P b)])
    lsc := toll_lsc hp
  }
  exact skim_bound t b x

section
-- Flow time approximation by chords.
-- With the same estimate as Relics.Boundary.chord_bound.
omit hp [Digit] [Spring.{1,1}] [SweepEstimates.{0,1}] [Charge.{1}] in
lemma tendsto_drift {X : Type*} [MetricSpace X] [Space X] [CompleteSpace X]
    (r : Ray X) (a x : X) (s : ℝ≥0)
    {J : Type*} {t : J → I} {l : Filter J} (ht : Tendsto (fun j => (t j : ℝ)) l (𝓝 0))
    (v : J → ℝ≥0) (hs : ∀ j, (s : ℝ) = t j * (v j : ℝ)) :
    Tendsto (fun j => chord x (r.flow (v j) a) (t j)) l (𝓝 (r.flow s x)) := by
  have h := ht.mul_const (dist a x)
  rw [zero_mul] at h
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h
  have e : chord x (r.flow (v j) x) (t j) = r.flow s x := by
    apply r.eq_flow
    · rw [dist_comm, dist_chord_left, Ray.dist_flow, hs j, mul_assoc]
    · apply (r.bus_chord ..).trans
      rw [Ray.bus_flow, hs j]
      exact le_of_eq (by ring)
  rw [← e]
  exact (dist_chord_tip ..).trans
    (mul_le_mul_of_nonneg_left (r.dist_flow_le ..) (t j).2.1)

omit [Digit] [Spring.{1,1}] [SweepEstimates.{0,1}] in
lemma toll_flow {X : Type 1}
    [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
    (r : Ray X) (s : ℝ≥0) (x : ι → X) :
    fee P (fun i => r.flow s (x i)) ≤ fee P x := by
  let t (n : ℕ) : I := ⟨1/(n+1 : ℝ), by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      simp⟩
  let v (n : ℕ) : ℝ≥0 := (n+1)*s
  have hs (n : ℕ) : (s : ℝ) = t n * (v n : ℝ) := by
    simp only [t, v]
    push_cast
    field_simp
  let a : X := Classical.ofNonempty
  let b n (_ : ι) := r.flow (v n) a
  have hm : Tendsto (fun n i => chord (x i) (b n i) (t n)) atTop
      (𝓝 (fun i => r.flow s (x i))) :=
    tendsto_pi_nhds.2 fun i => tendsto_drift r a (x i) s (t := t)
      tendsto_one_div_add_atTop_nhds_zero_nat v hs
  have c := Charge.for_fee hp X
  refine le_of_tendsto' ((c.continuous.tendsto _).comp hm) fun n => ?_
  refine (c.convex x (b n) (t n)).trans ?_
  rw [show fee P (b n) = 0 from c.const _, mul_zero, add_zero, sub_mul, one_mul]
  exact sub_le_self _ (mul_nonneg (t n).2.1 (c.nonneg x))

end

namespace Mount
variable {A : Arena} (m : B.Mount A) {X : Type} [Alphabet X] [AddCommGroup X] [PureSpace (A X)]

omit [Charge.{1}] [SweepEstimates.{0,1}] in
lemma fee_z (x : ι → A X) (t : ℝ≥0) :
    fee P (fun i => m.z t (x i)) = fee P x :=
  (toll hp (PreservesInterpolation.wMap_run (g B X)) (isometry_run (g B X))
    (fun i => m.put (x i) ⊠ B.gold X t)).trans <|
      (fee_pad hp (fun i => m.put (x i)) _).trans
        (toll hp m.wMap_put (Isometry.of_dist_eq m.dist_put) _)

theorem fee_send (x : ι → A X) (t : ℝ≥0) :
    fee P (fun i => m.send t (x i)) ≤ fee P x :=
  (toll_skim hp _ (fun i => m.y t (x i))).trans <|
    (toll_flow hp _ _ (fun i => m.z t (x i))).trans_eq (fee_z hp m x t)

theorem fee_post [Arena.Facts] (x : ι → A X) {t : ℝ≥0} (hx : ∀ i, Caps 0 t (x i)) :
    fee P (fun i => m.post (x i)) = fee P x := by
  apply le_antisymm
  · simpa only [m.send_caps (hx _)] using fee_send hp m x t
  · rw [← fee_z hp m x t, ← fee_pad hp (fun i => m.post (x i)) (B.anc X 0)]
    have h := toll_flow hp (c B X) t (fun i => m.y t (x i))
    simpa only [← m.recover (hx _), ← m.split (hx _)] using h

end Mount

end OAI.NumberTheory.Transcendence.PeriodBounds.RecenteringSystem
