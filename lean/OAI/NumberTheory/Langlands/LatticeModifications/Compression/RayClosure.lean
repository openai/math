module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.RayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActLength
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ActPair
import OAI.NumberTheory.Langlands.Tits.Heating
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Closure of ray and calibration laws

Pass to the limit in length, pair and chord estimates for activation,
using convergence results for the deficit and the ledger.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Langlands

open Langlands.EN _root_.Filter Topology

section Chord

variable {K : LabelKit} {H : Geo K} {A N M : Lab K}
  {S T r : ℝ} {x y : State H ((A.prod N).prod M)}


private lemma weight {a U D : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ S)
    (hx : Activation S x) (hu : a * S ≤ U) (hd : a * deficit S x ≤ D) :
    a * dist ((joint H A N M).ray x (2 * S)) (result S x (2 * S)) ≤ 10 * √(U * D) := by
  have dx := hx.nonneg
  refine (mul_le_mul_of_nonneg_left (hx.split (by linarith)) ha).trans ?_
  rw [mul_left_comm, ← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
  rw [show a ^ 2 * (S * deficit S x) = (a * S) * (a * deficit S x) by ring]
  have := (mul_nonneg ha hs).trans hu
  gcongr

public lemma extract_chord (hs : 0 ≤ S) (ht : 0 ≤ T)
    (hx : Activation S x) (hy : Activation T y) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let U := (1 - r) * S + r * T
    let z := interp x y r
    dist (extract U z) (interp (extract S x) (extract T y) r) ≤
      22 * √(U * deficit U z) := by
  intro U z
  let D := deficit U z
  let ξ := joint H A N M
  let p := ξ.ray z (2 * U)
  let q := interp (ξ.ray x (2 * S)) (ξ.ray y (2 * T)) r
  have hr1 := sub_nonneg.mpr hr'
  have x0 := mul_nonneg hr1 hx.nonneg
  have y0 := mul_nonneg hr hy.nonneg
  have sx := mul_nonneg hr1 hs
  have sy := mul_nonneg hr ht
  have conc : _ ≤ D := deficit_interp S T x y hr hr'
  have hd := (add_nonneg x0 y0).trans conc
  have hu : 0 ≤ U := add_nonneg sx sy

  have gap : (1 - r) * ξ.busemann 0 x + r * ξ.busemann 0 y - ξ.busemann 0 z ≤ D := by
    unfold D deficit ξ U
    unfold deficit at x0 y0
    linear_combination x0 + y0
  have pq : dist p q ≤ 2 * √(U * D) := by
    have h := ξ.heat_interp 0 x y (by positivity : 0 ≤ 2 * S) (by positivity : 0 ≤ 2 * T) hr hr'
    rw [show (1 - r) * (2 * S) + r * (2 * T) = 2 * U by unfold U;ring] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h.trans ((mul_le_mul_of_nonneg_left gap (by positivity)).trans (le_of_eq (by ring)))
  let q' := interp (result S x (2 * S)) (result T y (2 * T)) r
  have e : interp (extract S x) (extract T y) r = (split q').2 := by
    unfold q' result
    rw [interp_tens, split_tens]
  have qq : dist q q' ≤ 10 * √(U * D) + 10 * √(U * D) :=
    (dist_interp_interp_le _ _ _ _ hr hr').trans (add_le_add
      (weight hr1 hs hx (le_add_of_nonneg_right sy)
        ((le_add_of_nonneg_right y0).trans conc))
      (weight hr ht hy (le_add_of_nonneg_left sx)
        ((le_add_of_nonneg_left x0).trans conc)))
  rw [e]
  exact (dist_split_snd_le p q').trans ((dist_triangle ..).trans ((add_le_add pq qq).trans
    (le_of_eq (by unfold D;ring))))

end Chord


variable {ι B : Type} [Fintype ι] [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit} {H : Geo finiteKit}
  {w S T r : ℝ} {m : Msg ι B M} {J : Mark ι B D} {x y : State H D.lab}

private lemma ready (hx : OK w m J S x) {t : Trial ι B M} {ε}
    (ht : t.Good m J ε) (hf : t.stage.Full m.σ) :
    Ready t.stage.a.C t.stage.b.noise S (t.input m J S x) := by
  have := hx.good.split
  have := hx.good.control
  exact ht.valid.ready (hx.trial t).mark hx.caps hf

private lemma mix_trial (hx : OK w m J S x) (hy : OK w m J T y) {t : Trial ι B M} {ε}
    (ht : t.Good m J ε) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    t.input m J ((1 - r) * S + r * T) (interp x y r) =
      interp (t.input m J S x) (t.input m J T y) r :=
  (ht.valid.interp_input (hx.trial t) hy.caps hr hr').symm

variable [Finite B]

private lemma freq (hx : OK w m J S x) :
    ∃ᶠ t in trials m J, t.stage.Full m.σ ∧ t.Good m J 1 :=
  (trials_full_frequently hx.msg hx.mark).and_eventually (eventually_good zero_lt_one)

variable [RealAPI] [ReadAPI] [ThermalAPI] [ActAPI]


private lemma calibration (hx : OK w m J T x) : CalLaws w m J T x where
  converges := hx.tendsto_cost
  nonneg := hx.cost_nonneg
  red_nonneg := hx.red_nonneg
  reduced := hx.red_sq
  lower L f := by
    have := hx.good.split
    have := hx.good.control
    have h : IsClosed {z : State H M | Low L f z 0} := by
      unfold Low Emit
      refine isClosed_eq ((isometry_push _).continuous.comp ?_) ?_ <;> fun_prop
    refine h.mem_of_frequently_of_tendsto ?_ hx.tendsto_compress
    exact (freq hx).mono (fun _ ht => (ready hx ht.2 ht.1).low_extract L f)
  length := by
    have := hx.good.split
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hx.cost_nonneg)
    exact le_of_tendsto_of_tendsto_of_frequently
      ((hx.tendsto_compress.lon.sub hx.tendsto_len).abs)
      (hx.tendsto_cost.const_mul _)
      ((freq hx).mono (fun _ ht => (ready hx ht.2 ht.1).length))
  zero := hx.zero_time

private lemma concavity (hx : OK w m J S x) (hy : OK w m J T y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 - r) * cost m J S x + r * cost m J T y ≤ cost m J ((1 - r) * S + r * T) (interp x y r) := by
  refine le_of_tendsto_of_tendsto_of_frequently
    ((hx.tendsto_cost.const_mul _).add (hy.tendsto_cost.const_mul _))
    (hx.mix hy.caps hr hr').tendsto_cost ((freq hx).mono (fun _ ht => ?_))
  rw [mix_trial hx hy ht.2 hr hr']
  exact deficit_interp _ _ _ _ hr hr'


private lemma chord (hx : OK w m J S x) (hy : OK w m J T y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let U := (1 - r) * S + r * T
    let z := interp x y r
    dist (compress m J U z) (interp (compress m J S x) (compress m J T y) r) ≤
      22 * √(U * cost m J U z) := by
  have := hx.good.split
  have hz := hx.mix hy.caps hr hr'
  dsimp only
  refine le_of_tendsto_of_tendsto_of_frequently
    (hz.tendsto_compress.dist (hx.tendsto_compress.interp hy.tendsto_compress tendsto_const_nhds))
    ((hz.tendsto_cost.const_mul _).sqrt.const_mul _)
    ((freq hx).mono (fun _ ht => ?_))
  rw [mix_trial hx hy ht.2 hr hr']
  exact extract_chord hx.nonneg hy.nonneg
    (ActAPI.activation _ _ (ready hx ht.2 ht.1))
    (ActAPI.activation _ _ (ready hy ht.2 ht.1)) hr hr'

public lemma pair_energy (hx : OK w m J S x) (hy : OK w m J T y)
    {U : ℝ} (hs : S ≤ U) (ht : T ≤ U) :
    let c := cost m J ((S + T) / 2) (interp x y (1 / 2))
    let d := dist (compress m J S x) (compress m J T y)
    |calPair w m J S x T y - d ^ 2| ≤
      1000 * (U * c + √(U * c) * (d + U * √(rate H M))) := by
  have := hx.good.split
  have hz := hx.mix hy.caps (show 0 ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (S + T) / 2 = (1 - 1 / 2) * S + 1 / 2 * T := by ring
  have d := hx.tendsto_compress.dist hy.tendsto_compress
  have c := hz.tendsto_cost.const_mul U

  dsimp only
  rw [e]
  refine le_of_tendsto_of_tendsto_of_frequently
    (((hx.tendsto_pair hy.caps).sub (d.pow 2)).abs)
    ((c.add (c.sqrt.mul (d.add_const _))).const_mul _)
    ((freq hx).mono (fun _ h => ?_))
  rw [mix_trial hx hy h.2 (by norm_num) (by norm_num), ←e]
  exact (ready hx h.2 h.1).pair (ready hy h.2 h.1) hs ht

/- Scalar conversion of the energy estimate into an additive metric error. -/

section
omit [RealAPI] [ReadAPI] [ThermalAPI] [ActAPI]

private lemma root_bound {p d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : |p - d ^ 2| ≤ e ^ 2 + e * d) :
    -((2 * e) ^ 2) ≤ p ∧ |d - √p| ≤ 2 * e := by
  obtain ⟨l, u⟩ := abs_le.mp h
  refine ⟨by nlinarith [sq_nonneg (d - e)], abs_le.mpr ⟨?_, ?_⟩⟩
  · have : √p ≤ d + 2 * e := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  · by_cases a : d ≤ 2 * e
    · linarith [Real.sqrt_nonneg p]
    have b : d - 2 * e ≤ √p := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith


private lemma factor_bound {c U ε : ℝ} (g : Good H w) (hu : 0 ≤ U) (hp : 0 ≤ ε)
    (hc : c ≤ ε * U * w) :
    let e := pairFactor M ε * U * √w
    √(U * c) ≤ e ∧ U * c + √(U * c) * (U * √(rate H M)) ≤ e ^ 2 := by
  have hw := g.pos.le
  have s : √(U * c) ≤ √ε * U * √w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt hp]
    linear_combination U * hc
  dsimp only
  unfold pairFactor
  constructor
  · refine s.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt (by positivity),
    Real.sqrt_mul hp, g.rate, Real.sqrt_mul hw]
  linear_combination U * hc + U * √w * √(Real.log (Nat.card M)) * s +
      U ^ 2 * √ε * √(Real.log (Nat.card M)) * (Real.sq_sqrt hw)

end


private lemma pairs (hx : OK w m J S x) (hy : OK w m J T y) :
    PairLaws 2000 w m J S x T y where
  interp_ok := hx.mix hy.caps
  concave := concavity hx hy
  chord := fun a b => (chord hx hy a b).trans (by gcongr; norm_num)
  pair := by
    intro U hs ht ε hp hc
    obtain ⟨l, r⟩ := factor_bound (M:=M) hx.good (hx.nonneg.trans hs) hp hc
    let e := pairFactor M ε * U * √w
    have e0 : 0 ≤ e := (Real.sqrt_nonneg _).trans l
    dsimp only
    rw [show 2000 * pairFactor M ε * U * √w = 2 * (1000 * e) by unfold e;ring]
    refine root_bound dist_nonneg (by positivity) ((pair_energy hx hy hs ht).trans ?_)
    unfold e
    linear_combination 1000 * dist (compress m J S x) (compress m J T y) * l +
      1000 * r + 999000 * (sq_nonneg (pairFactor M ε * U * √w))

public theorem rayAPI : RayAPI where
  calibration := calibration
  pairs := Classical.epsilon_spec ⟨2000, by norm_num, pairs⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
