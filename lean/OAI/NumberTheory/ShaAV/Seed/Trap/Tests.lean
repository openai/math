module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Construction
public import OAI.NumberTheory.ShaAV.Disc.Basic
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.Mark.Transverse
import OAI.NumberTheory.ShaAV.Mark.JetAnalytic
import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Disc estimates for local trapping

Here we check the local analytic input to `Construction`, uniformly at all
nonarchimedean worlds. Take the discs from `DiscKit` around arbitrary points,
with a smaller uniform radius r that can be as small as desired. In particular
on each such disc, if we trivialize via a maximal coordinate and normalize
to agree with our given frame at the disc center, the metric weight is constant,
by the properties in `MetricKit`. Sections then have Taylor series in these
trivializations, with Cauchy bounds from the supremum of `fee`. We use derivatives
in directions of unit size as our tests. Vanishing of all the derivatives of
the section tuple along some such direction (at a common zero) is exactly the
failure of transversality, by the jet criterion `Mark.jet_transverse_iff`.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {X : AV} {w : World} {p : X.Params} {r : ℝ}

private structure Chart (p : X.Params) (w : World) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  larger : ∃ ρ, p.Disc w ρ ∧ r * X.slack w ≤ ρ

namespace Chart

variable (h : Chart p w r)
include h

private lemma disc : p.Disc w r := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  exact hd.shrink h.pos (by mist only [le, h.pos])

variable [X.Standard] [X.Algebraic]

private lemma near (x : X) {z} (hz : w.sup z < r) :
    X.chord w (x + p.disc w z) x < (X.slack w)⁻¹ := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  have hz' : w.sup z < ρ := by mist only [le, hz]
  mist only [hd.add_lip_zero x hz', le, hz]

variable [MetricKit]

omit h in
private lemma compare (c x y : X) :
    centered X w c x y ≤ X.slack w * X.chord w y x ∧
    X.chord w y x ≤ X.slack w * centered X w c x y :=
  have e : c - x - (c - y) = y - x := by abel
  ⟨X.chord_of_sub_eq w e, X.chord_of_sub_eq w e.symm⟩

private lemma dist (c x : X) {z} (hz : w.sup z < r) :
    w.sup z * r ≤ centered X w c x (x + p.disc w z) ∧
    centered X w c x (x + p.disc w z) * r ≤ w.sup z := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  have hz' : w.sup z < ρ := by mist only [le, hz]
  mist only [le, hd.add_lip_zero x hz', hd.add_antilip_zero x hz', hz,
    compare (w := w) c x (x + p.disc w z)]

private lemma cover {c x y : X} (hy : centered X w c x y < r^2) :
    ∃ z, w.sup z < r ∧ x + p.disc w z = y := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  have d := compare (w := w) c x y
  obtain ⟨z, hz, rfl⟩ := hd.add_surj (x := x) (y := y) (by mist only [hy, le, d, h.pos])
  exact ⟨z, by mist only [hy, le, d, h.pos, hd.add_antilip_zero x hz], rfl⟩

end Chart

section
variable {x : X} {i : X.ι} (n : ℕ)

/-- Conversion to an affine frame. -/
private def aff (X : AV) (n : ℕ) (i : X.ι) (y : X) :=
  X.normer n y ^ 1 / X.coord y i ^ (n^2 * 1)

variable [MetricKit] [X.Standard] [X.Algebraic]

private lemma aff_norm (hi : X.Peak w x i) :
    w.v (aff X n i x) * (X.weight w x * X.size w x)^(n^2) = X.meter n 1 w x := by
  rw [aff, pow_one, mul_one, AV.meter, pow_one, map_div₀, map_pow, hi.eq, mul_pow]
  mist only [X.weight_normer_nat w n x]

private lemma aff_ne (hi : X.Peak w x i) : aff X n i x ≠ 0 := by
  mist +canonProp only [aff_norm n hi, X.meter_pos n 1 w x]

variable [Mist.Ultra w.v]

private lemma Chart.ratio (h : Chart p w r) (hi : X.Peak w x i)
    {z} (hz : w.sup z < r) :
    w.v (aff X n i (x + p.disc w z) / aff X n i x) * X.meter n 1 w x =
      X.meter n 1 w (x + p.disc w z) := by
  rw [← aff_norm n hi, ← aff_norm n (h.disc.add_peak hi hz),
    X.weight_const w (h.near x hz), map_div₀, ← mul_assoc, div_mul_cancel₀]
  exact (w.v.pos (aff_ne n hi)).ne'

end

private lemma direction (w : World) {ι : Type} [Finite ι] {z : ι → ℂ} (hz : z ≠ 0) :
    ∃ v t, w.sup v = 1 ∧ t ≠ (0 : ℂ) ∧ z = t • v := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hz
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := w.exists_eq_sup z
  have h := w.sup_pos.mpr hz
  have ne := w.v.pos_iff.mp (hj.symm ▸ h)
  exact ⟨(z j)⁻¹ • z, z j, by mist only [hj, h], ne, (smul_inv_smul₀ ne _).symm⟩

open Mark

variable [NNData] {x : X} {i : X.ι} {n : ℕ}

/-- Jet in affine frame normalized at x. -/
private def series (X : AV) (n : ℕ) (x : X) (i : X.ι) (f : X → ℂ) :=
  (aff X n i x)⁻¹ • jet X x i (n^2 * 1) (X.geo n 1 f)

private def TestsSlope (X : AV) (n : ℕ) (x : X) (i : X.ι) (v : Fin X.g → ℂ)
    (L : (X → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ X.sec n 1, L f = slope v (series X n x i f)

/-- Directional derivative, extended linearly from sections. -/
private def test (X : AV) (n : ℕ) (w : World) (x : X) : Set ((X → ℂ) →ₗ[ℂ] ℂ) :=
  {L | ∃ i v, X.Peak w x i ∧ w.sup v = 1 ∧ TestsSlope X n x i v L}

private lemma testsSlope (n : ℕ) (hi : X.Peak w x i) (v : Fin X.g → ℂ) :
    ∃ L, TestsSlope X n x i v L := by
  let geo : X.sec n 1 →ₗ[ℂ] X.forms (n^2 * 1) := (X.geoLM n 1).restrict fun _ => id
  let op := (slope v).comp ((aff X n i x)⁻¹ • ((jetLM hi.ne _).comp geo))
  obtain ⟨L, h⟩ := op.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun h ⟨f,hf⟩⟩

namespace Chart

variable [X.Standard] [X.Algebraic]

variable (h : Chart X.param w r)
include h

variable {f : X → ℂ}

private lemma hasSeries (hi : X.Peak w x i) (hf : f ∈ X.sec n 1) :
    w.HasSeries (fun _ => r)
      (fun z => let y := x + X.param.disc w z; (aff X n i y / aff X n i x) * f y)
      (series X n x i f) := by
  rw [series, ← jet_smul hi.ne _ (X.mem_sec.mp hf)]
  refine (jet_hasSeries_disc h.disc hi (Submodule.smul_mem _ _ (X.mem_sec.mp hf))).congr ?_
  intro z _
  simp only [localFn, Pi.smul_apply, smul_eq_mul, aff, AV.geo]
  ring

variable [MetricKit] [Mist.Ultra w.v] {B : ℝ}

private lemma gauss (hi : X.Peak w x i) (hf : f ∈ X.sec n 1)
    (hb : ∀ x, X.fee n 1 w f x ≤ B) :
    w.Gauss (fun _ => r) (series X n x i f) (B / X.meter n 1 w x) := by
  refine (h.hasSeries hi hf).gauss fun z hz => ?_
  rw [le_div_iff₀ (X.meter_pos ..), map_mul, mul_right_comm,
    h.ratio n hi (w.sup_lt h.pos hz), mul_comm]
  exact hb _

private lemma slope_bound (hi : X.Peak w x i) (hf : f ∈ X.sec n 1)
    (hB : 0 < B) (hb : ∀ x, X.fee n 1 w f x ≤ B) {v : Fin X.g → ℂ} (hv : w.sup v = 1) :
    w.v (slope v (series X n x i f)) * X.meter n 1 w x ≤ B / r := by
  have pos := X.meter_pos n 1 w x
  rw [slope_apply, ← le_div_iff₀ pos]
  have bound := div_nonneg (div_pos hB h.pos).le pos.le
  refine (w.v_sum _ _ bound (fun j _ => ?_)).trans (by mist only)
  have coeff := (h.gauss hi hf hb).coeff_uniform h.pos (Finsupp.single j 1)
  rw [Finsupp.degree_single, pow_one] at coeff
  mist only [pos, coeff, w.le_sup v j, hv, h.pos]

private lemma error (hi : X.Peak w x i) (hf : f ∈ X.sec n 1)
    (hb : ∀ x, X.fee n 1 w f x ≤ 1) {z} (hz : w.sup z < r) :
    let y := x + X.param.disc w z
    w.v (aff X n i y / aff X n i x * f y - f x - slope z (series X n x i f)) *
      X.meter n 1 w x ≤ (w.sup z / r)^2 := by
  have hs := h.hasSeries hi hf
  have const := hs.constantCoeff (fun _ => h.pos)
  simp only [h.disc.zero, add_zero, div_self (aff_ne n hi), one_mul] at const
  have coeff := (h.gauss hi hf hb).coeffBound (fun _ => h.pos)
  have err := (hs z (fun j => (w.le_sup z j).trans_lt hz)).ultra_linear_aux coeff
    (div_nonneg (w.sup_nonneg z) h.pos.le) (by mist only [hz])
    (fun j => by rw [div_mul_cancel₀ _ h.pos.ne']; exact w.le_sup z j)
  rw [const, ← sub_sub] at err
  intro y
  have pos := X.meter_pos n 1 w x
  rw [← le_div_iff₀ pos, slope_apply, div_eq_inv_mul _ (X.meter ..), ← one_div]
  simpa only [y, mul_comm] using err

private lemma step (c : X) (hi : X.Peak w x i)
    {v : Fin X.g → ℂ} (hv : w.sup v = 1) {L} (hL : TestsSlope X n x i v L)
    {t : ℂ} (ht : w.sup (t • v) < r) :
    ∃ a, Step w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) r x L
      (x + X.param.disc w (t • v)) t a := by
  have size : w.sup (t • v) = w.v t := by mist only [hv]
  have dist := h.dist c x ht
  rw [size] at dist
  refine ⟨_, dist.1, dist.2, h.ratio n hi ht, fun f hf hb => ?_⟩
  rw [hL f hf, ← slope_smul, ← size]
  exact h.error hi hf hb ht

private lemma taylor (c : X) (n : ℕ) :
    TaylorCover w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) (test X n w) r where
  pos := h.pos
  small := h.small
  weight_pos := X.meter_pos n 1 w
  first := by
    rintro x L ⟨i,v,hi,hv,hL⟩ f hf B hB hb
    rw [hL f hf]
    exact h.slope_bound hi hf hB hb hv
  trial := by
    rintro x L ⟨i,v,hi,hv,hL⟩
    obtain ⟨t, pos, small⟩ := w.dense_values le_rfl (pow_pos h.pos 4)
    have ht : w.sup (t • v) < r := by mist only [small, hv, h.pos, h.small]
    obtain ⟨a, ha⟩ := h.step c hi hv hL ht
    exact ⟨_, t, a, pos, small, ha⟩
  cover := by
    intro x y pos near
    obtain ⟨z,hz,rfl⟩ := h.cover near
    obtain ⟨v,t,hv,-,rfl⟩ := direction w (show z ≠ 0 by
      rintro rfl
      rw [h.disc.zero, add_zero, centered, X.chord_self] at pos
      exact lt_irrefl _ pos)
    obtain ⟨i,hi⟩ := X.exists_peak w x
    obtain ⟨L,hL⟩ := testsSlope n hi v
    exact ⟨L, ⟨i,v,hi,hv,hL⟩, t, h.step c hi hv hL hz⟩

end Chart

variable [MetricKit]

private lemma clear_iff [X.Standard] [X.Algebraic] [SmoothKit] (w : World)
    (f : Fin X.g → X → ℂ) (hf : ∀ j, f j ∈ X.sec n 1) :
    Clear (test X n w) f ↔ X.Transverse (n^2 * 1) (fun j => X.geo n 1 (f j)) := by
  let F j := X.geo n 1 (f j)
  have form j : F j ∈ X.forms (n^2 * 1) := X.mem_sec.mp (hf j)
  have zero x : x ∈ zeros F ↔ ∀ j, f j x = 0 := by simp [zeros, F, AV.geo]
  have eq {x i v L} (hi : X.Peak w x i) (hL : TestsSlope X n x i v L) (j) :
      L (f j) = 0 ↔ slope v (jet X x i (n^2 * 1) (F j)) = 0 := by
    rw [hL _ (hf j), series, map_smul, smul_eq_zero_iff_right (inv_ne_zero (aff_ne n hi))]
  constructor
  · intro clear x hx
    obtain ⟨i,hi⟩ := X.exists_peak w x
    refine (jet_transverse_iff form hi.ne hx).mpr ?_
    intro h vanish
    by_contra ne
    obtain ⟨v,t,hv,ht,rfl⟩ := direction w ne
    obtain ⟨L,hL⟩ := testsSlope n hi v
    refine clear x L ⟨i,v,hi,hv,hL⟩ ((zero x).mp hx) (fun j => (eq hi hL j).mpr ?_)
    simpa [slope_smul, ht] using vanish j
  · rintro trans x L ⟨i,v,hi,hv,hL⟩ h0 vanish
    have hx := (zero x).mpr h0
    have bad := (jet_transverse_iff form hi.ne hx).mp (trans x hx) v
      (fun j => (eq hi hL j).mp (vanish j))
    simp [bad] at hv

public theorem tests [NNTheory] [SmoothKit] [DiscKit] : TestsExist := by
  intro X _ _ ε pos
  obtain ⟨F,_,d⟩ := AV.Algebraic.exists_defined (X := X)
  have hp := X.param_defined (d.mono (le_alg _))
  obtain ⟨r,hr,lt⟩ := exists_between (lt_min (lt_min pos one_pos)
    (div_pos (inv_pos.mpr X.param.discSlack.bound_pos) X.slack.bound_pos))
  obtain ⟨⟨hε,h1⟩,small⟩ := (by simpa only [lt_min_iff] using lt)
  refine ⟨r, hr, h1, hε.le, fun n w _ c => ?_⟩
  have chart : Chart X.param w r := ⟨hr, h1, _, DiscKit.global_disc hp w, by
    mist only [hr, small, X.param.discSlack.le_bound w, X.slack.le_bound w]⟩
  exact ⟨_, chart.taylor c n, clear_iff w⟩

end SAV.Trap
