module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.AntiphonAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
# Extracting an economical pulse probe
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Traj Compression EN ArithmeticIntersections.Meters _root_.Filter Real
open scoped Topology

/-- Input identifications for lengths and energies. -/
public structure Identities : Prop where
  period {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : Env p ι) (T : Traj p ι) (he : E.Λ = T.Λ) (h : E.Ok) :
    0 < E.dest.J.vol ∧ 0 < E.dest.J0.vol ∧
      Fr.rate E.g T.M = T.mean - log E.dest.J.vol
  norm {H : Geo finiteKit} {w : ℝ} (hw : Good H w)
    {M Q : Lab finiteKit} (q : Piece M Q) :
    dist (coolDir H q) 0 ^ 2 ≤ w * log (Nat.card Q)

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Geo finiteKit} {M : Lab finiteKit}

omit [DecidableEq ι] in
private theorem volterm {z : Msg ι Unit M} (hz : z.Valid) {J : ML ι Unit} (hv : 0 < J.vol) :
    volumeTerm z J = log J.vol + z.weight := by
  rw [volumeTerm, log_div hv.ne' (Finset.prod_pos (fun i _ => hz.pos i)).ne',
    log_prod (fun i _ => (hz.pos i).ne'), Msg.weight, Finset.sum_neg_distrib]
  ring

section
variable (hI : Identities) {u : Entry p ι} {A K : ℝ} (hu : u.Ready K A)
include hu

private theorem ready_bounded : u.T.Bounded K :=
  ⟨u.D, hu.pos, hu.bounds.test hu.thick⟩

variable {P : PhysicalModel p H} {w : ℝ} {z : Msg ι Unit M}
  (hp : PlayLaws ι P w) (hz : z.Valid)
include hI hp hz

private theorem vol_bound (ha : 1 ≤ A) :
    volumeTerm z u.E.dest.J0 ≤ z.weight + log A := by
  have hn := hp.dist_sq u.E le_rfl hu.pos.le hu.bounds.bounds
  rw [sub_zero] at hn
  have hr : 0 ≤ Fr.rate u.E.g u.T.M := nonneg_of_mul_nonneg_right
    (hn ▸ sq_nonneg _) (mul_pos (pow_pos hu.pos _) hp.good.pos)
  obtain ⟨h1, h2, eq⟩ := hI.period u.E u.T hu.bounds.eq hu.bounds.ok
  have hv := Real.log_le_log h2 hu.vol
  rw [log_mul (by linarith) h1.ne'] at hv
  rw [volterm hz h2]
  linarith [hu.sane.mean]

private theorem played_case {t : ℝ} (ht : t ∈ Set.Ioc 0 u.D) :
    ∃ x, Caps u.E.lab x 0 t ∧
      u.play P z t = compress z u.E.dest t x ∧
      calLen w z u.E.dest t x = (z.weight + Fintype.card ι * cLen H w) * t * w := by
  have hb := hu.bounds.bounds.mono ht.2
  refine ⟨_, hp.caps u.E ht.1.le hb, ?_, ?_⟩
  · rw [Entry.play, ← hu.bounds.eq, hp.played_eq u.E hz ht.1.le hb]
    rfl
  obtain ⟨h1, _, eq⟩ := hI.period u.E u.T hu.bounds.eq hu.bounds.ok
  rw [calLen, backLen, volterm hz h1, hp.lon u.E ht.1.le hb, eq, hu.sane.mean]
  ring

end

section
variable {P : Lab finiteKit} (ξ : Tits (State H (M.prod P))) {h : ℝ} (hh : 0 < h)

private def test (h : ℝ) : Thorn H M :=
  ⟨P, 0, ξ.ray 0 h⟩

include hh

private theorem test_energy : (test ξ h).energy 0 = h^2 * dist ξ 0 ^ 2 := by
  change dist (0 ⊗ₑ 0) (ξ.ray 0 h) ^ 2 = _
  rw [zero_tens_zero, dist_comm, ξ.dist_ray_base _ hh.le, mul_pow]

private theorem test_pulse (x : State H M) :
    -h * ξ.busemann 0 (x ⊗ₑ 0) ≤ (test ξ h).pulse 0 x ∧
    (test ξ h).pulse 0 x ≤ -h * ξ.busemann 0 (x ⊗ₑ 0) + dist 0 x ^ 2 / 2 := by
  have aux : dist 0 (x ⊗ₑ (0 : State H P)) = dist 0 x := by
    rw [← zero_tens_zero, dist_tens_tens_right]
  rw [Thorn.pulse, test_energy ξ hh, show (test ξ h).energy x =
    dist (x ⊗ₑ 0) (ξ.ray 0 h)^2 from rfl]
  constructor
  · have a := ξ.dist_ray_sq_le 0 (x ⊗ₑ 0) hh.le
    rw [dist_comm _ (x ⊗ₑ 0), aux] at a
    linarith
  · have a := ξ.busemann_le_Q 0 (x ⊗ₑ 0) hh
    rw [Tits.Q, le_div_iff₀ (by positivity)] at a
    linarith

end

private theorem short {m K} {P : PhysicalModel p H} {w : ℝ} {z : Msg ι Unit M}
    (hp : ShellLaws m K P w z) {u : Entry p ι} (hb : u.T.Bounded K)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), dist 0 (u.play P z t)^2 / 2 ≤ t * δ := by
  let a := (z.disp H w + u.T.mean + m.soot)*w/2
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), t*a ≤ δ :=
    (continuous_id'.mul continuous_const).continuousWithinAt.eventually
      (ge_mem_nhds (by simpa))
  filter_upwards [self_mem_nhdsWithin, ev] with t ht he
  change 0 < t at ht
  rw [dist_comm, Entry.play]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he ht.le)
  unfold a
  linear_combination (abs_le.mp (hp.norm_sq hb ht.le)).2 / 2

omit [DecidableEq ι] in
private theorem cost [ThermalAPI] {d : ℕ} {z : Msg ι Unit M} {w : ℝ}
    (hd : Nat.card ι ≤ d) (hp : Good H w) :
    |z.disp H w - z.weight| ≤ d * thermalC ∧
    |(Fintype.card ι : ℝ) * cLen H w| ≤ d * thermalC := by
  have more : (Fintype.card ι : ℝ) * thermalC ≤ d * thermalC :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast show Fintype.card ι ≤ d by simpa using hd)
      (by linarith [one_le_thermalC])
  have h := hp.thermal
  constructor
  · refine le_trans ?_ more
    rw [Msg.disp, add_sub_cancel_left, correction]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show |c2 H w (z.scale i)| ≤ thermalC by
        rw [abs_of_nonpos (h.nonpos _)]
        linarith [h.lower (z.scale i)])
  · refine le_trans ?_ more
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonpos h.len_nonpos]
    exact mul_le_mul_of_nonneg_left (by linarith [h.len_lower]) (Nat.cast_nonneg _)

private theorem build [ThermalAPI] (hI : Identities)
    {d : ℕ} {A γ β C : ℝ} {k : ℕ}
    (hlaw : DetectorLaws d A γ β C k) (ha : 1 ≤ A)
    {ε : ℝ} (hβ : 0 < β) (he : 3*β ≤ ε) (hg : 4*β ≤ γ)
    {m : Micro} (hf : Fired m) (hac : Accuracy k (m.lg ^ 220) m.smoke) :
    Antiphon d A (γ/2) ε (2*(d*thermalC + β) + log A + |C|) m := by
  intro p ι _ _ hd H P w hp M z K σ hz hs hσ u hu h hh
  have W := hf.shell hp hz
  have patch (v : Entry p ι) (hv : v.Ready K A) :=
    hf.patch hz hv.bounds.ok hv.thick
  obtain ⟨i⟩ : Nonempty ι := (Nat.card_pos_iff.mp hz.dim_pos).1
  have pos := hz.valid.pos i
  have sep := hz.separation i
  rw [hσ] at pos sep
  have small : σ ≤ m.smoke * (100 * K) := calc
    _ ≤ K*σ := le_mul_of_one_le_left pos.le hz.k_ok.1
    _ ≤ m.smoke := sep
    _ ≤ _ := le_mul_of_one_le_right hac.pos.le (by linarith [hz.k_ok.1])
  obtain ⟨R, Q, q, len, probe⟩ := hlaw hd hac le_rfl (patch u hu) hs hσ pos small
  have hw := hp.good.pos
  let ξ := coolDir H q
  have cost := cost (z := z) hd hp.good
  rw [abs_le, abs_le] at cost
  refine ⟨test ξ h, -(z.weight + Fintype.card ι * cLen H w) + 2*β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [cost, log_nonneg ha, abs_nonneg C, hβ]
  · rw [test_energy ξ hh, mul_assoc]
    gcongr
    refine (hI.norm hp.good q).trans ?_
    gcongr
    have v := vol_bound hI hu W.toPlayLaws hz.valid ha
    linarith only [len, v, cost, le_abs_self C, hβ]
  · filter_upwards [Ioc_mem_nhdsGT hu.pos, short W (ready_bounded hu)
      (δ := h*w*β) (by positivity)] with t ht s
    refine (test_pulse ξ hh _).2.trans ?_
    obtain ⟨x, hx, e, c⟩ := played_case hI hu W.toPlayLaws hz.valid ht
    have a := (probe hp.good t).1 x hx
    rw [← e, c] at a
    dsimp [ξ]
    linear_combination h*a + s
  · intro v hv t ht
    refine le_trans ?_ (test_pulse ξ hh _).1
    obtain ⟨x, hx, e, c⟩ := played_case hI hv W.toPlayLaws hz.valid ht
    have a := ((probe hp.good t).2 (patch v hv).mark x hx).1
    rw [← e, c] at a
    dsimp [ξ]
    have ht' := ht.1
    linear_combination h*a + t*h*w*he
  · intro v hv sep t ht
    refine le_trans ?_ (test_pulse ξ hh _).1
    obtain ⟨x, hx, e, c⟩ := played_case hI hv W.toPlayLaws hz.valid ht
    have a := ((probe hp.good t).2 (patch v hv).mark x hx).2 sep
    rw [← e, c] at a
    dsimp [ξ]
    have ht' := ht.1
    linear_combination h*a + t*h*w/2*hg

private theorem accurate (k : ℕ) : ∀ᶠ m in comap Micro.M atTop,
    Accuracy k (m.lg ^ 220) m.smoke := by
  have h : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
    tendsto_log_atTop.comp tendsto_comap
  filter_upwards [h.eventually (eventually_ge_atTop 2),
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero (220*k)).comp h).eventually
        (ge_mem_nhds zero_lt_one)] with m l s
  refine ⟨l.trans (le_self_pow₀ m.lg_gt.le (by decide)), m.smoke_pos, ?_⟩
  rw [← pow_mul, mul_comm]
  refine le_trans ?_ s
  dsimp [Micro.smoke]
  gcongr
  exact le_self_pow₀ m.lg_gt.le (by decide)

public theorem antiphonAPI [ThermalAPI] [DetectorAPI] [ShellAPI] (hI : Identities) :
    AntiphonAPI where
  exists_reply d A ha := by
    obtain ⟨γ, hγ, k⟩ := DetectorAPI.detector d A
    refine ⟨γ/2, by positivity, fun ε he => ?_⟩
    let β := min (γ/4) (ε/3)
    have hb : 0 < β := by unfold β; positivity
    obtain ⟨C, n, law⟩ := k β hb
    have ht := zero_lt_one.trans_le one_le_thermalC
    have ha' := log_nonneg ha
    refine ⟨2*(d*thermalC + β) + log A + |C|, by positivity, ?_⟩
    filter_upwards [ShellAPI.fire, accurate n] with m f a
    exact build hI law ha hb (by unfold β; grind) (by unfold β; grind) f a

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
