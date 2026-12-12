module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Band
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import OAI.NumberTheory.Transcendence.TateAlgebra.Points
import OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.Domain.Basics
import OAI.NumberTheory.Transcendence.LocalEstimates.MaximalIdeal.Maximal
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import Mathlib.Topology.MetricSpace.Contracting
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.PowerBounds

/-!
# Winding, roots, PID

Two circle norms suffice. Their behavior on a unit is already
very rigid, via perfect pairing against its inverse.

On an inner band, we get p-th roots up to monomial. We use a
contraction (Newton, fixed linearization).

Also: choosing and subdividing margins, for iterating.

Also: all ideals principal. Using TateAlgebra Noetherian and
point results, via bidisk. In particular the generator X-value
determines maps into quotients.

For rerouting here (now going via Domain.Basics rather than Flavor),
compare also Aff.noetherian and GeometricReroute.geometric,
even lines of code for surjections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
namespace Band

open OAI.NumberTheory.Transcendence.PeriodRelations.FiniteIntegrals

variable {K : Type} [NontriviallyNormedField K] {U V : Band K}

/-- Strict bilateral buffer between U and V. -/
structure Inside (U V : Band K) (d : ℝ) : Prop where
  small : d ≤ 1
  inner : V.lo < U.lo * d
  outer : U.hi < V.hi * d

lemma Inside.pos {d} (h : Inside U V d) : 0 < d :=
  pos_of_mul_pos_right ((V.pos _).trans h.inner) (U.pos _).le

lemma Inside.le {d} (h : Inside U V d) : U ≤ V :=
  ⟨h.inner.le.trans (mul_le_of_le_one_right (U.pos _).le h.small),
   h.outer.le.trans (mul_le_of_le_one_right (V.pos _).le h.small)⟩

section

variable [IsAlgClosed K]

lemma window (K : Type) [NontriviallyNormedField K] [IsAlgClosed K]
    {a b c d : ℝ} (ha : 0 ≤ a) (h : a < b) (k : b ≤ c) (l : c < d) :
    ∃ U : Band K, a < U.lo ∧ U.lo < b ∧ c < U.hi ∧ U.hi < d := by
  obtain ⟨x, ax, xb⟩ := Curves.DiskEstimates.lt_norm_lt K ha h
  obtain ⟨y, cy, yd⟩ := Curves.DiskEstimates.lt_norm_lt K (ha.trans (h.le.trans k)) l
  have xy := xb.trans (k.trans_lt cy)
  have xp := ha.trans_lt ax
  refine ⟨⟨fun t => if t then y else x, ?_, xy⟩, ax, xb, cy, yd⟩
  rintro (_ | _)
  exact norm_pos_iff.mp xp
  exact norm_pos_iff.mp (xp.trans xy)

variable (K) in
lemma cofinal {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < r) :
    ∃ U : Band K, U.lo < a ∧ b < U.hi ∧ U.hi < r :=
  let ⟨_, _, h⟩ := window K le_rfl ha hab hb
  ⟨_, h⟩

variable (K) in
lemma tiny {r} (hr : 0 < r) : ∃ U : Band K, U.hi < r :=
  let ⟨_, _, _, h⟩ := cofinal K (half_pos hr) le_rfl (half_lt_self hr)
  ⟨_, h⟩

lemma join {r} (hu : U.hi < r) (hv : V.hi < r) :
    ∃ W : Band K, U ≤ W ∧ V ≤ W ∧ W.hi < r :=
  let ⟨_, h, k, l⟩ := cofinal K (lt_min (U.pos _) (V.pos _))
    (le_trans (min_le_left ..) (U.lt.le.trans (le_max_left ..))) (max_lt hu hv)
  ⟨_, ⟨(lt_min_iff.mp h).1.le, (max_lt_iff.mp k).1.le⟩,
    ⟨(lt_min_iff.mp h).2.le, (max_lt_iff.mp k).2.le⟩, l⟩

omit [IsAlgClosed K] in
private lemma middle (U : Band K) {d} (hd : 0 < d) (hd' : d ≤ 1) : U.lo * d ≤ U.hi / d :=
  (mul_le_of_le_one_right (U.pos _).le hd').trans
    (U.lt.le.trans (le_div_self (U.pos _).le hd hd'))

lemma enlarge {r d} (hd : 0 < d) (hd' : d ≤ 1) (hr : U.hi < r * d) :
    ∃ V, Inside U V d ∧ V.hi < r :=
  let ⟨_, i, o, h⟩ := cofinal K (mul_pos (U.pos _) hd) (middle U hd hd') ((div_lt_iff₀ hd).mpr hr)
  ⟨_, ⟨hd', i, (div_lt_iff₀ hd).mp o⟩, h⟩

lemma Inside.split {d e} (h : Inside U V (d * e)) (hd : 0 < d) (d1 : d ≤ 1) (e1 : e ≤ 1) :
    ∃ W, Inside U W d ∧ Inside W V e := by
  have he := pos_of_mul_pos_right h.pos hd.le
  obtain ⟨_, i, i', o', o⟩ := window K (div_pos (V.pos _) he).le
    ((div_lt_iff₀ he).mpr (by rw [mul_assoc]; exact h.inner))
    (middle U hd d1)
    ((div_lt_iff₀ hd).mpr (show U.hi < V.hi * e * d by
      rw [mul_assoc, mul_comm e]; exact h.outer))
  exact ⟨_, ⟨d1, i', (div_lt_iff₀ hd).mp o'⟩, ⟨e1, (div_lt_iff₀ he).mp i, o⟩⟩

end

lemma Inside.discount {d} (h : Inside U V d) (b) {n : ℤ} (hn : n ≠ 0) :
    U.rad b ^ n < d * V.rad (pick n) ^ n := by
  rw [← div_lt_iff₀ (zpow_pos (V.pos _) _), ← div_zpow]
  have aux {r : ℝ} {m : ℤ} (r0 : 0 < r) (hr : r < d) (hm : 1 ≤ m) : r ^ m < d :=
    (zpow_le_zpow_right_of_le_one₀ r0 (hr.le.trans h.small) hm).trans_lt (by rwa [zpow_one])
  rcases lt_or_gt_of_ne hn with hn | hn
  · simp only [pick, not_le.mpr hn, decide_false]
    rw [← inv_div, inv_zpow, ← zpow_neg]
    exact aux (div_pos (V.pos _) (U.pos _))
      ((div_lt_iff₀' (U.pos _)).mpr (h.inner.trans_le
        (mul_le_mul_of_nonneg_right (U.lo_le _) h.pos.le))) (by omega)
  simp only [pick, hn.le, decide_true]
  exact aux (div_pos (U.pos _) (V.pos _))
    ((div_lt_iff₀' (V.pos _)).mpr ((U.le_hi b).trans_lt h.outer)) hn

variable [IsUltrametricDist K] [CompleteSpace K]

lemma coeff_bound (f : U.A) (b n) : ‖U.coeff f n‖ * U.rad b ^ n ≤ ‖U.rim b f‖ := by
  simpa [rim_coeff, rad] using Series.norm_coeff_le (U.rim b f) n

/-- A shared peak for a unit.

The product against the inverse at exponent zero has a
contributing term of norm at least one. It must saturate the
norm bound at *each* radius, by multiplicativity. -/
theorem peak (f : U.A) (u : IsUnit f) :
    ∃ n, U.coeff f n ≠ 0 ∧
      ∀ b, ‖U.coeff f n‖ * U.rad b ^ n = ‖U.rim b f‖ := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨n, m, nm, h⟩ :
      ∃ n m, n + m = 0 ∧ 1 ≤ ‖U.coeff f n‖ * ‖U.coeff g m‖ := by
    by_contra! hn
    have t := Series.norm_hasSum_lt (coeff_mul U f g 0) zero_lt_one (by
      rintro ⟨i, j⟩
      split
      · rw [norm_mul]; exact hn _ _ ‹_›
      simp)
    simp [hg] at t
  refine ⟨n, fun e => ?_, fun b => (coeff_bound ..).eq_of_not_lt (fun lt => ?_)⟩
  · norm_num [e] at h
  have prod : ‖U.rim b f‖ * ‖U.rim b g‖ = 1 := by
    rw [← norm_mul, ← map_mul, hg, map_one, norm_one]
  apply lt_irrefl (1 : ℝ)
  calc
    1 ≤ (‖U.coeff f n‖ * U.rad b ^ n) * (‖U.coeff g m‖ * U.rad b ^ m) := by
      rwa [mul_mul_mul_comm, ← zpow_add₀ (U.pos b).ne', nm, zpow_zero, mul_one]
    _ ≤ _ * ‖U.rim b g‖ := mul_le_mul_of_nonneg_left (coeff_bound ..)
      (mul_nonneg (norm_nonneg _) (zpow_pos (U.pos _) _).le)
    _ < ‖U.rim b f‖ * ‖U.rim b g‖ := mul_lt_mul_of_pos_right lt
      (pos_of_mul_pos_right (prod.symm ▸ zero_lt_one) (norm_nonneg _))
    _ = 1 := prod

/-- Winding exponent for the coordinate would have to be divisible by p. -/
theorem no_root (U : Band K) {p : ℕ} (hp : 1 < p) (f : U.A) :
    f ^ p ≠ (U.X : U.A) := by
  intro hf
  have uf : IsUnit f := (isUnit_pow_iff (by omega : p ≠ 0)).mp (hf.symm ▸ U.X.isUnit)
  obtain ⟨n, ne, h⟩ := peak f uf
  have ratio : (U.hi / U.lo) ^ n = ‖U.rim true f‖ / ‖U.rim false f‖ := by
    rw [← h, ← h, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ne), div_zpow]
  have rim (b) : ‖U.rim b f‖ ^ p = U.rad b := by
    rw [← norm_pow, ← map_pow, hf, show ↑U.X = U.mon 1 from rfl, rim_norm_mon, zpow_one]
  have pow : (U.hi / U.lo) ^ (n * (p : ℤ)) = (U.hi / U.lo) ^ (1 : ℤ) := by
    rw [zpow_mul, zpow_natCast, ratio, div_pow, rim, rim, zpow_one]
  have eq := (zpow_right_strictMono₀ ((one_lt_div (U.pos false)).mpr U.lt)).injective pow
  have eq' : n.natAbs * p = 1 := by simpa [Int.natAbs_mul] using congrArg Int.natAbs eq
  have := (mul_eq_one.mp eq').2
  omega

lemma shifted (f : U.A) (n : ℤ) :
    U.coeff (f * U.mon (-n)) 0 = U.coeff f n := by
  rw [← (coeff_mul ..).tsum_eq, tsum_eq_single (n, -n)]
  · simp
  rintro ⟨i, j⟩ ne
  simp only [coeff_mon]
  split
  · rw [ite_eq_right, mul_zero]
    intro contra; exact ne (Prod.ext (by dsimp; omega) contra.symm)
  rfl

lemma normalized (f : U.A) (u : IsUnit f) :
    ∃ (g : U.A) (c : K) (n : ℤ), f = c • g * U.mon n ∧ U.coeff g 0 = 1 ∧ ‖g‖ ≤ 1 := by
  obtain ⟨n, ne, h⟩ := peak f u
  refine ⟨(U.coeff f n)⁻¹ • (f * U.mon (-n)), U.coeff f n, n, ?_, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ ne, one_smul, mul_assoc, ← mon_add]; simp
  · rw [coeff_smul, shifted, inv_mul_cancel₀ ne]
  · rw [U.norm_le zero_le_one]
    intro b
    rw [map_smul, map_mul, norm_smul, norm_inv, norm_mul, rim_norm_mon,
      zpow_neg, ← h, mul_assoc, mul_inv_cancel₀ (zpow_pos (U.pos _) _).ne',
      mul_one, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

lemma Inside.close {d} (h : Inside U V d) {g : V.A} (hg : V.coeff g 0 = 1) (ng : ‖g‖ ≤ 1) :
    ‖clip h.le g - 1‖ < d := by
  rw [U.norm_lt h.pos]
  intro b n
  rw [coeff_sub, coeff_one, coeff_clip]
  split
  · subst n; simpa [hg] using h.pos
  rw [sub_zero]
  have hn : n ≠ 0 := Ne.symm ‹_›
  have bd := (coeff_bound g (pick n) n).trans ((V.rim_le ..).trans ng)
  by_cases e : V.coeff g n = 0
  · simpa [e] using h.pos
  refine (mul_lt_mul_of_pos_left (h.discount b hn) (norm_pos_iff.mpr e)).trans_le ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right h.pos.le bd

/-! Newton on the 1-ball, linearizing at 1. -/

section

variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
open IsUltrametricDist

private lemma ball {r : ℝ} (hr : r ≤ 1) {x : R} (hx : ‖x - 1‖ ≤ r) : ‖x‖ ≤ 1 := by
  rw [← sub_add_cancel x 1]
  exact (norm_add_le_max ..).trans (max_le (hx.trans hr) (norm_one.le))

private lemma pow_sub_one {r : ℝ} (hr : r ≤ 1) {x : R} (hx : ‖x - 1‖ ≤ r)
    (n : ℕ) : ‖x ^ n - 1‖ ≤ r := by
  simpa using (Oars.diff_one (ball hr hx) norm_one.le n).trans hx

private lemma linearize {r : ℝ} (hr : r ≤ 1) {x y : R}
    (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) (n : ℕ) :
    ‖x ^ n - y ^ n - n * (x - y)‖ ≤ r * ‖x - y‖ := by
  have r0 := (norm_nonneg _).trans hx
  induction n with
  | zero => simpa using mul_nonneg r0 (norm_nonneg (x - y))
  | succ n ih =>
    rw [show x ^ (n+1) - y ^ (n+1) - (↑(n+1) : R) * (x - y) =
      (x ^ n - y ^ n - n * (x - y)) * y + ((x ^ n - 1) + n * (y - 1)) * (x - y) by
      push_cast; ring]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · exact (mul_le_of_le_one_right (norm_nonneg _) (ball hr hy)).trans ih
    · exact mul_le_mul_of_nonneg_right ((norm_add_le_max ..).trans (max_le
        (pow_sub_one hr hx n) ((norm_mul_le ..).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one R n)).trans hy))))
        (norm_nonneg _)

omit [CompleteSpace K] in
lemma root_ball [NormedAlgebra K R] [CompleteSpace R]
    {n : ℕ} {z : R} (hz : ‖z - 1‖ < ‖(n : K)‖ ^ 2) : ∃ y : R, y ^ n = z := by
  have ne : (n : K) ≠ 0 := by
    intro e
    simp [e] at hz
    exact (norm_nonneg _).not_gt hz
  have pos := norm_pos_iff.mpr ne
  let r := ‖(n : K)‖⁻¹ * ‖z - 1‖
  have r0 : 0 ≤ r := by unfold r; positivity
  have hr : r < ‖(n : K)‖ := (inv_mul_lt_iff₀ pos).mpr (by rwa [← sq])
  let c : NNReal := ⟨‖(n : K)‖⁻¹ * r, by positivity⟩
  have hc : (c : ℝ) < 1 := (inv_mul_lt_iff₀ pos).mpr (by rwa [mul_one])
  let B := Metric.closedBall (1 : R) r
  have one : (1 : R) ∈ B := Metric.mem_closedBall_self r0
  let f (x : R) := x - (n : K)⁻¹ • (x ^ n - z)
  have lip {x y} (hx : x ∈ B) (hy : y ∈ B) : dist (f x) (f y) ≤ c * dist x y := by
    have eq : f y - f x = (n : K)⁻¹ • (x ^ n - y ^ n - n * (x - y)) := by
      rw [smul_sub, show (n : R) * (x - y) = (n : K) • (x - y) by
        rw [Algebra.smul_def, map_natCast], inv_smul_smul₀ ne]
      unfold f; simp only [smul_sub]; abel
    rw [dist_comm, dist_eq_norm, eq, norm_smul, norm_inv, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx hy
    rw [show (c : ℝ) = ‖(n : K)‖⁻¹ * r from rfl, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (linearize (hr.le.trans (norm_natCast_le_one K n)) hx hy n)
      (inv_nonneg.mpr pos.le)
  have maps : Set.MapsTo f B B := by
    intro x hx
    rw [Metric.mem_closedBall]
    refine (IsUltrametricDist.dist_triangle_max _ (f 1) _).trans (max_le ((lip hx one).trans
      ((mul_le_of_le_one_left dist_nonneg hc.le).trans hx)) ?_)
    simp [f, norm_smul, norm_sub_rev (1 : R), r]
  have con : ContractingWith c (maps.restrict f B B) :=
    ⟨hc, by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      exact lip x.property y.property⟩
  obtain ⟨x, -, eq, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps con one (edist_ne_top _ _)
  change x - (n : K)⁻¹ • (x ^ n - z) = x at eq
  exact ⟨x, by simpa [ne, sub_eq_zero] using eq⟩

end

theorem Inside.root [IsAlgClosed K] {p : ℕ} (hp : 0 < p)
    (h : Inside U V (‖(p : K)‖ ^ 2))
    (f : V.A) (u : IsUnit f) :
    ∃ (n : ℤ) (y : U.A), clip h.le f = (y ^ p) * ↑(U.X ^ n) := by
  obtain ⟨g, c, n, rfl, hg, ng⟩ := normalized f u
  obtain ⟨y, hy⟩ := root_ball (h.close hg ng)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hp
  exact ⟨n, z • y, by rw [map_mul, clip_mon, map_smul, smul_pow, hz, hy, X_pow]⟩

/-! PID -/

open TateAlgebra

private def sign (b : Bool) : ℤ := if b then 1 else -1

private lemma represent (U : Band K) :
    ∃ q : T Bool K 1 →ₐ[K] U.A,
      Function.Surjective q ∧
      ∀ b, q (T.X b) =
        (U.scale b ^ sign b)⁻¹ • U.mon (sign b) := by
  let x b := (U.scale b ^ sign b)⁻¹ • U.mon (sign b)
  have h (b) : ‖x b‖ ≤ 1 := by
    have p : pick (sign b) = b := by cases b <;> rfl
    simpa [x, norm_smul, norm_mon, p, rad] using
      (inv_mul_cancel₀ (zpow_pos (U.pos b) (sign b)).ne').le
  let q : T Bool K 1 →ₐ[K] U.A := T.eval h
  have e (b) : q (T.X b) = x b := T.eval_X _ _
  have pre (n : ℤ) : ∃ a, q a = U.mon n ∧ ‖a‖ ≤ ‖U.mon n‖ := by
    let b := pick n
    have bn : sign b * n.natAbs = n := by
      simp only [sign, b, pick, decide_eq_true_eq]; split <;> omega
    refine ⟨U.scale b ^ n • (T.X b) ^ n.natAbs, ?_, ?_⟩
    · rw [map_smul, map_pow, e]
      unfold x
      rw [smul_pow, mon_pow, smul_smul,
        inv_pow, ← zpow_natCast, ← zpow_mul, bn, mul_inv_cancel₀ (zpow_ne_zero _ (U.ne _)),
        one_smul]
    rw [norm_smul, norm_zpow, norm_mon]
    exact mul_le_of_le_one_right (zpow_pos (U.pos _) _).le
      ((norm_pow_le ..).trans (by rw [T.norm_X]; simp))
  choose a e1 e2 using pre
  suffices s : Function.Surjective q from ⟨q, s, e⟩
  intro f
  have hsum : Summable (fun n => U.coeff f n • a n) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
    refine squeeze_zero_norm (a := fun n => ‖U.coeff f n • U.mon n‖) (fun n => ?_)
      (by simpa only [norm_zero] using (U.hasSum f).summable.tendsto_cofinite_zero.norm)
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left (e2 n) (norm_nonneg (U.coeff f n))
  have map := hsum.hasSum.map q (T.continuous_eval _)
  simp_rw [Function.comp_def, map_smul, e1] at map
  exact ⟨_, map.unique (U.hasSum f)⟩

private lemma aff [IsAlgClosed K] (U : Band K) :
    IsNoetherianRing U.A ∧ RationalMax K U.A := by
  obtain ⟨p, hp, -⟩ := represent U
  exact ⟨isNoetherianRing_of_surjective _ _ p.toRingHom hp, LocalEstimates.MaximalIdeal.rationalMax p hp⟩

open OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry in
private lemma determines (I : Ideal U.A) (φ ψ : U.A →ₐ[K] U.A ⧸ I)
    (h : φ U.X = ψ U.X) : φ = ψ := by
  obtain ⟨q, surj, x⟩ := represent U
  have hm (n) : φ (U.mon n) = ψ (U.mon n) := by
    have eu : Units.map φ.toMonoidHom U.X = Units.map ψ.toMonoidHom U.X := Units.ext h
    rw [← X_pow]
    apply_fun (· ^ n) at eu
    rw [← map_zpow, ← map_zpow] at eu
    exact congrArg Units.val eu
  let p := (Ideal.Quotient.mkₐ K I).comp q
  have hp : Function.Surjective p := (Ideal.Quotient.mkₐ_surjective K I).comp surj
  let D : Domain.Aff K := { vars := Bool, rel := RingHom.ker p }
  let e : (U.A ⧸ I) ≃ₐ[K] D.R := (Ideal.quotientKerAlgEquivOfSurjective hp).symm
  have eq : e.toAlgHom.comp (φ.comp q) = e.toAlgHom.comp (ψ.comp q) :=
    Domain.Aff.unique_ball fun b => by simp only [AlgHom.comp_apply, x, map_smul, hm]
  apply AlgHom.ext
  intro f
  obtain ⟨y, rfl⟩ := surj f
  exact e.injective (DFunLike.congr_fun eq y)

private lemma principal_ker (p : U.A →ₐ[K] K) : (RingHom.ker p).IsPrincipal := by
  let c := Algebra.ofId K U.A
  let g := (U.X : U.A) - c (p U.X)
  let I := Ideal.span {g}
  let q := Ideal.Quotient.mkₐ K I
  have eq : q = q.comp (c.comp p) :=
    determines I _ _ (by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g))
  suffices hide : RingHom.ker p = I by rw [hide]; unfold I; infer_instance
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    refine Ideal.Quotient.eq_zero_iff_mem.mp (show q f = 0 from ?_)
    rw [eq, AlgHom.comp_apply, AlgHom.comp_apply, hf, map_zero, map_zero]
  · unfold I
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simp [g, c]

private lemma pid {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (h : ∀ m : Ideal R, m.IsMaximal → m.IsPrincipal) : IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P pp pne
  obtain ⟨m, mm, pm⟩ := Ideal.exists_le_maximal P pp.ne_top
  obtain ⟨⟨f, hf⟩⟩ := h m mm
  have fm : f ∈ m := hf.symm ▸ (Ideal.mem_span_singleton_self f)
  suffices fp : f ∈ P by
    have : P = m := le_antisymm pm (by
      rw [hf]; exact (Ideal.span_singleton_le_iff_mem _).mpr fp)
    exact this.symm ▸ h m mm
  by_contra fn
  have small : P ≤ m • P := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp (hf ▸ pm hx)
    exact Ideal.mul_mem_mul fm ((pp.mem_or_mem hx).resolve_left fn)
  obtain ⟨r, hr, hfix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul m P
    (IsNoetherian.noetherian P) small
  apply pne
  refine le_bot_iff.mp fun x hx => ?_
  by_contra xn
  have e : r = 1 := mul_right_cancel₀ (show x ≠ 0 from xn) ((hfix x hx).trans (one_mul _).symm)
  exact mm.ne_top ((Ideal.eq_top_iff_one m).mpr (e ▸ hr))

instance [IsAlgClosed K] : IsPrincipalIdealRing U.A := by
  obtain ⟨_, hm⟩ := aff U
  apply pid
  intro m h
  obtain ⟨p, rfl⟩ := hm m h
  exact principal_ker p

end Band
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
