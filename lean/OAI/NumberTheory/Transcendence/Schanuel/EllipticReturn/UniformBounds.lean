module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Uniformity
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Paths
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.MarkingBound
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.JetBounds
import OAI.NumberTheory.Transcendence.Schanuel.LengthTransfer.Displacement
import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement

/-!
# Uniform elliptic calibration

Compose the approximations along a pair of paths in the compact region
and apply a permutation at one endpoint. The marked pairs give bounds
on each edge, and the total error controls displacement around the loop.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open Presentation Circuit CAT Leakage Equiv Filter PathCalibration
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {P : Pattern w}
variable {s : Shape} {X : Type} [Alphabet X] {ρ : Deck →* Perm X}

namespace CalibrationData

variable (R : CalibrationData s P ρ)
variable (D : ι → ℕ) [∀ i, NeZero (D i)]

def edge (a b : CompactRegion) : PostMat (mode w D ◇ P.block X) :=
  fun i => Meromorphic.exactTransport (R.pt a i) (R.pt b i) (D i)

variable {a b : CompactRegion}

def path (S : Steps s.r a b) : PostMat (mode w D ◇ P.block X) :=
  fun i => ((List.range S.n).reverse.map fun j => R.edge D (S.v j) (S.v (j+1)) i).prod

def plus : PostMat (mode w D ◇ P.block X) :=
  fun i => R.path D s.back i * (P.modeEmbed _ (ρ M)).mat i

def minus : PostMat (mode w D ◇ P.block X) :=
  fun i => (P.modeEmbed _ (ρ M⁻¹)).mat i * R.path D s.there i

section band

variable (sheetTransport : Meromorphic.TransportEstimates.{0})
include sheetTransport

lemma path_band (S : Steps s.r a b) (i : ι) :
    InBand (imageBand (P.rep X ρ i)) (R.path D S i) := by
  refine List.prod_induction (InBand _) (fun _ _ => InBand.image_mul)
    (InBand.image_one _) ?_
  intro v hv
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hv
  exact imageBand.exactTransport sheetTransport R.deg_pos (R.mark _ _) (R.mark _ _) (D i)

lemma plus_band :
    ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (R.plus D i) :=
  .of_forall fun i => (R.path_band D sheetTransport _ i).image_mul (P.modeEmbed_image _ ρ _ i)

lemma minus_band :
    ∀ᶠ i in w.U, InBand (imageBand (P.rep X ρ i)) (R.minus D i) :=
  .of_forall fun i => (P.modeEmbed_image _ ρ _ i).image_mul (R.path_band D sheetTransport _ i)

end band

variable {D} {η H : ℝ}

section tracing

variable (sheetTransport : Meromorphic.TransportEstimates.{0}) (tune : Tuned w D η H)
include sheetTransport tune

lemma edge_traces (d : dist (b.val : ℂ) a.val < s.r) :
    ExpClose w (R.edge D a b) (fun _ => 1) := by
  obtain ⟨near, short⟩ := s.near a b d
  have hh : 1 ≤ s.h := (by norm_num : (1 : ℝ) ≤ 4).trans s.high
  have neg : -s.h * η / H < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) tune.1) tune.2.1
  refine ExpClose.of_error neg (bound_one w)
    (tune.short_bound sheetTransport R.deg_pos hh (.of_forall fun i => ?_)
      (.of_forall fun i => ?_) (.of_forall fun i => ?_))
  · rw [R.z]
    exact s.core a
  · rw [R.z, R.z]
    exact short.le
  · rw [R.z]
    exact (R.move near _).symm

lemma path_traces (S : Steps s.r a b) :
    ExpClose w (R.path D S) (fun _ => 1) := by
  have traces := expClose_prod (List.range S.n).reverse (fun j hj =>
    R.edge_traces sheetTransport tune (S.short j (List.mem_range.mp (List.mem_reverse.mp hj))))
  refine traces.congr (.of_forall fun _ => rfl) (.of_forall fun i => ?_)
  apply List.prod_eq_one
  intro v hv
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
  rfl

lemma plus_traces :
    ExpClose w (R.plus D) (P.modeEmbed _ (ρ M)).mat := by
  simpa only [one_mul] using! (R.path_traces sheetTransport tune s.back).mul
    (ExpClose.refl (P.modeEmbed_bound _ (ρ M)))

lemma minus_traces :
    ExpClose w (R.minus D) (P.modeEmbed _ (ρ M⁻¹)).mat := by
  simpa only [mul_one] using! (ExpClose.refl (P.modeEmbed_bound _ (ρ M⁻¹))).mul
    (R.path_traces sheetTransport tune s.there)

end tracing

variable {E : ThermalSystem w} {B : Broadcast} {A : StateSpace}
variable [CauchyBound] [TightFix E] [HasHol E] [E.Buffered] [B.Buffered] [A.Buffered]
variable (diskCalibration : DiskCalibration)
variable {T : Transmission E P B A} [T.Buffered]
variable (pal : RowMaps E.cold) (tail : pal.Tailed tailNorm)
variable {Y δ t T' B₀ y ζ ε : ℝ} (tune : Tuned w D η H) (geo : s.Geom H Y δ)
variable {f : CompactRegion → A X} (pf : Prepared s.rules P.k H Y δ η t T' B₀ y ζ ε ρ f)

section leaks
include diskCalibration tail tune geo pf

lemma edge_leak {xx yy : ℕ → E (P.block X)}
    (hx : UL.Lim xx (T.stone 1 (f a))) (hy : UL.Lim yy (T.stone 1 (f b))) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      pal.modeLeak (mode w D) (R.edge D a b) (xx n) (yy n) ≤ 10^6 * η := by
  have wf : MarkedPair P H (s.l a) (s.l b) (R.pt a) (R.pt b) (f a) (f b)
      (4 * B₀ / 2) (2 * ε / 2) (2 * ε) := by
    rw [show 4 * B₀ / 2 = 2 * B₀ by ring, show 2 * ε / 2 = ε by ring]
    exact R.markedPair geo pf a b
  refine (wf.bound diskCalibration R.deg_pos T pal tail pf.rules_rate.quotas ?_ ?_ hx hy).mono
    fun n h => h tune wf.nearX.drift wf.nearY.drift
  · rw [← pf.rules_rate.short]
    exact (pf.fee a).le
  · rw [show 2 * ζ / 2 = ζ by ring]
    exact (pf.fee' a).le

variable [ShearLaws]

lemma path_leak (sheetTransport : Meromorphic.TransportEstimates.{0}) (S : Steps s.r a b)
    {x : CompactRegion → ℕ → E (P.block X)} (hx : ∀ c, UL.Lim (x c) (T.stone 1 (f c))) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      pal.modeLeak (mode w D) (R.path D S) (x a n) (x b n) ≤ 4 ^ S.n * (10^6 * η) := by
  have edges : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ j ∈ Set.Iio S.n,
      pal.modeLeak (mode w D) (R.edge D (S.v j) (S.v (j+1)))
        (x (S.v j) n) (x (S.v (j+1)) n) ≤ 10^6 * η :=
    (eventually_all_finite (Set.finite_Iio _)).mpr fun _ _ =>
      R.edge_leak diskCalibration pal tail tune geo pf (hx _) (hx _)
  filter_upwards [edges] with n hn
  have h := leak_range pal (fun j => E.cold (mode w D) ⊠ x (S.v j) n) S.n
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^6) tune.1.le)
    (fun j => R.edge D (S.v j) (S.v (j+1)))
    (fun j hj => (R.edge_traces sheetTransport tune (S.short j hj)).left.moderate) hn
  rw [S.start, S.stop] at h
  exact h

lemma loop_leak (sheetTransport : Meromorphic.TransportEstimates.{0})
    {x : CompactRegion → ℕ → E (P.block X)} (hx : ∀ c, UL.Lim (x c) (T.stone 1 (f c)))
    (he : ∀ n, x regionTranslate n = run (P.embed (ρ M)) (x regionI n)) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      max (pal.modeLeak (mode w D) (R.plus D) (x regionI n) (x regionI n))
          (pal.modeLeak (mode w D) (R.minus D) (x regionI n) (x regionI n))
      ≤ s.rules.C * η := by
  filter_upwards [R.path_leak diskCalibration pal tail tune geo pf sheetTransport s.there hx,
    R.path_leak diskCalibration pal tail tune geo pf sheetTransport s.back hx] with n there back
  change _ ≤ max (4 ^ s.there.n) (4 ^ s.back.n) * 10 ^ 6 * η
  rw [mul_assoc]
  have pos : 0 ≤ 10 ^ 6 * η := mul_nonneg (by norm_num) tune.1.le
  have end_eq : E.cold (mode w D) ⊠ x regionTranslate n = run (P.modeEmbed _ (ρ M))
      (E.cold (mode w D) ⊠ x regionI n) := by rw [he n, P.run_modeEmbed]
  apply max_le
  · unfold RowMaps.modeLeak plus
    rw [pal.law.pre _ _ _ (P.modeEmbed_bound _ _).moderate
      (R.path_traces sheetTransport tune s.back).left.moderate, ← end_eq]
    exact back.trans (mul_le_mul_of_nonneg_right (le_max_right ..) pos)
  · rw [RowMaps.modeLeak,
      ← pal.law.post _ _ _ (P.modeEmbed_bound _ (ρ M⁻¹)).moderate
        (R.path_traces sheetTransport tune s.there).left.moderate] at there
    have rev : run (P.modeEmbed _ (ρ M⁻¹)) (E.cold (mode w D) ⊠ x regionTranslate n) =
        E.cold (mode w D) ⊠ x regionI n := by
      rw [end_eq, map_inv, P.modeEmbed_inv, run_inv]
    rw [rev] at there
    exact there.trans (mul_le_mul_of_nonneg_right (le_max_left ..) pos)

end leaks

variable [ShearLaws]
include diskCalibration tail tune geo

lemma lamp (sheetTransport : Meromorphic.TransportEstimates.{0}) :
    CalibratedProbe s.rules P.k H Y δ η ρ
      (LengthTransfer.delta T pal (mode w D) (R.plus D) (R.minus D)) := by
  have p := R.plus_traces sheetTransport tune
  have m := R.minus_traces sheetTransport tune
  have bp := R.plus_band D sheetTransport
  have bm := R.minus_band D sheetTransport
  refine ⟨LengthTransfer.tangentBound_delta T pal tail ρ _ _ _ p m bp bm, ?_⟩
  intro _ _ _ _ _ _ f pf
  rw [LengthTransfer.delta, mul_comm _ (max _ _)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  classical
  let x (c : CompactRegion) : ℕ → E (P.block X) := if c = regionTranslate then
      fun n => run (P.embed (ρ M)) ((T.stone 1 (f regionI)).rep n)
    else (T.stone 1 (f c)).rep
  have hx (c : CompactRegion) : UL.Lim (x c) (T.stone 1 (f c)) := by
    unfold x
    split
    · subst c
      rw [pf.end_eq]
      exact T.lim_stone_run (UL.lim_rep _) _
    · exact UL.lim_rep _
  apply le_of_tendsto
    (((LengthTransfer.eventuallyZeroLeakage_delta pal ρ _ _ p.left bp).tendsto (hx _) (hx _)).max
      ((LengthTransfer.eventuallyZeroLeakage_delta pal ρ _ _ m.left bm).tendsto (hx _) (hx _)))
  apply R.loop_leak diskCalibration pal tail tune geo pf sheetTransport hx
  intro n
  simp [x, endpoints_ne]

end CalibrationData

public theorem UniformCalibration.of_estimates :
    ExistsLambda → ReturnDisksAtScale → Curves.Cover.RET → DiskCalibration → Meromorphic.TransportEstimates.{0} →
    CauchyBound → ShearLaws → UniformCalibration := by
  intro ex tr ret diskCalibration sheetTransport crown leak
  obtain ⟨s⟩ := shape ex tr
  refine ⟨s.rules, ?_⟩
  intro ι w E P B A _ _ _ _ _ T _ pal tail H Y δ geo η hη X _ ρ
  change s.Geom _ _ _ at geo
  obtain ⟨n, tune⟩ := exists_tuned_dyadic w hη (lt_of_lt_of_le (by norm_num)
    (s.high.trans geo.height))
  obtain ⟨R⟩ := rigging s P ρ
  exact ⟨_, R.lamp diskCalibration (T := T) pal tail tune geo sheetTransport⟩

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
