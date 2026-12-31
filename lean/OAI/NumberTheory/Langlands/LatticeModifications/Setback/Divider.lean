module

public import OAI.NumberTheory.Langlands.Theta
public import OAI.AlgebraicGeometry.Langlands.Ban
import OAI.NumberTheory.Langlands.Witt.WB
import OAI.NumberTheory.Langlands.Witt.Adic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roam

/-!
# Realizing a small ratio in an analytic family

Test the ratio in the untilt on each classical sample. A separated denominator
and strictly small ratios give an analytic Witt-vector representative even of
uniformly positive depth. The key is to peel until the leading Teichmüller term
is sufficiently accurate for all the samples simultaneously.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Setback.Divider

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands Langlands

open Langlands.Witt IsUltrametricDist

variable {p : ℕ} [Fact p.Prime]
variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
variable [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

local notation "X" => A →ₐ[K] K
local notation "R" => Ban K A
local notation "e" => Ban.eval

private lemma norm_sub_le_max {M : Type} [NormedAddCommGroup M] [IsUltrametricDist M]
    (x y : M) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using norm_add_le_max x (-y)

section

open Affinoid

/-- Strictly small on all classical samples implies norm strictly small. -/
lemma norm_lt_one (f : R) (h : ∀ z : X, ‖e z f‖ < 1) : ‖f‖ < 1 := by
  classical
  obtain ⟨n, a, g, r⟩ := Ban.approx f _ (half_pos (zero_lt_one' ℝ))
  let m := ringExpChar K ^ n
  have mp : 0 < m := pow_pos (by unfold ringExpChar; omega) _
  have gap (z : X) : ‖e z f - g z‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact (r z).2
  have ga (z : X) : ‖g z‖ ^ m = ‖z a‖ := by rw [← (r z).1, norm_pow]
  have half_lt : (1 : ℝ) / 2 < 1 := by norm_num
  have small (z : X) : ‖z a‖ < 1 := by
    rw [← ga]
    apply pow_lt_one₀ (norm_nonneg _) _ mp.ne'
    exact sub_sub_cancel (e z f) (g z) ▸ lt_of_le_of_lt (norm_sub_le_max ..)
      (max_lt (h z) ((gap z).trans_lt half_lt))
  have smaller (x : Berk A) : x a < 1 := by
    by_contra! hx
    have u := isRegion_laurent K (∅ : Finset A) {a}
    have hh : x ∈ laurent ∅ {a} := by simpa [laurent]
    have : Nontrivial u.alg := by
      obtain ⟨y, _⟩ := u.isDom.surj hh
      exact y.nontrivial
    obtain ⟨z⟩ := nonempty_pt K (A := u.alg)
    have := u.isDom.mem (Berk.pt z)
    rw [Berk.map_pt] at this
    exact not_le.mpr (small (z.comp u.res)) (this.2 a (by simp))
  obtain ⟨z⟩ := nonempty_pt K (A := A)
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn
    ⟨Berk.pt z, Set.mem_univ _⟩ (Berk.continuous_eval a).continuousOn
  suffices ‖f‖ ^ m < 1 by exact lt_of_not_ge fun l => not_le.mpr this (one_le_pow₀ l)
  rw [← norm_pow_eq]
  refine lt_of_le_of_lt ?_ (max_lt (pow_lt_one₀ (by positivity) half_lt mp.ne') (smaller x))
  refine (Ban.norm_le_iff (by positivity)).mpr fun v => ?_
  rw [map_pow, norm_pow]
  conv_lhs => rw [← sub_add_cancel (e v f) (g v)]
  rcases le_max_iff.mp (norm_add_le_max (e v f - g v) (g v)) with l | l
  · exact (pow_le_pow_left₀ (norm_nonneg _) (l.trans (gap v)) m).trans (le_max_left ..)
  · exact (pow_le_pow_left₀ (norm_nonneg _) l m).trans
      ((ga v).le.trans ((hx (Set.mem_univ (Berk.pt v))).trans (le_max_right ..)))

end

variable [CharP K p] [PerfectRing K p]
local notation "W" => WB p R

def loc (z : X) : W →+* WB p K :=
  WB.map p (e z).toRingHom (Ban.norm_eval_le z)

lemma loc_le (x : W) (z) : ‖loc z x‖ ≤ ‖x‖ := WB.norm_map_le ..

lemma le_of_loc (x : W) {r : ℝ} (hx : ∀ z, ‖loc z x‖ ≤ r) : ‖x‖ ≤ r := by
  refine WB.norm_le_of_map _ _ ?_ x r hx
  intro x b h
  obtain ⟨z⟩ := Affinoid.nonempty_pt K (A := A)
  exact (Ban.norm_le_iff ((norm_nonneg _).trans (h z))).mpr h

lemma loc_teich (x : R) (z) :
    loc z (WB.teich p x) = WB.teich p (e z x) :=
  WB.map_teich ..

lemma split (x : W) :
    ∃ d y, x = WB.teich p d + y * (p : W) ∧ ∀ z, ‖loc z y‖ ≤ ‖loc z x‖ := by
  let d := x.digit 0
  obtain ⟨w, hw⟩ := p_dvd_sub x.witt
  let u := x - WB.teich p d
  have him : u.witt = w * p := by
    have eqn : d = x.witt.coeff 0 := by
      simpa [d, WB.digit] using x.witt.digit_pow 0
    unfold u
    rw [map_sub, WB.witt_teich, eqn, hw, mul_comm]
  obtain ⟨y, hy⟩ := (WB.exists_witt w).mpr ⟨‖u‖, fun i => by
    rw [← w.digit_mul_pow_add i 1, pow_one, ← him]; exact u.norm_digit_le _⟩
  have uy : u = y * p := WB.witt_injective (by rw [him, map_mul, hy, map_natCast])
  refine ⟨d, y, sub_eq_iff_eq_add'.mp uy, fun z => WB.norm_le.mpr fun i => ?_⟩
  change ‖(loc z y).witt.digit i‖ ≤ _
  rw [← (loc z y).witt.digit_mul_pow_add i 1, pow_one,
    ← map_natCast (WB.witt («R» := K)) p, ← map_mul,
    ← map_natCast (loc z) p, ← map_mul, ← uy]
  refine ((loc z u).norm_digit_le _).trans ?_
  rw [show u = _ - _ from rfl, map_sub]
  refine (norm_sub_le_max ..).trans (max_le le_rfl ?_)
  rw [loc_teich, WB.norm_teich]
  have h := (loc z x).norm_digit_le 0
  rw [loc, WB.digit_map] at h
  exact h

variable (t : Tag p K)

def θ (z : X) : W →+* Untilt t.primitive :=
  t.theta.comp (loc z)

lemma θ_le (z : X) (x : W) : ‖θ t z x‖ ≤ ‖loc z x‖ := t.norm_theta_le ..

lemma θ_teich (z : X) (x : R) :
    ‖θ t z (WB.teich p x)‖ = ‖e z x‖ := by
  change ‖t.theta _‖ = _
  rw [loc_teich, t.norm_theta_teich]

/-- A small substitute for p. -/
lemma substitute :
    ∃ b : W, ‖b‖ < 1 ∧ ∀ z, θ t z b = p := by
  let y : WB p K := p - WB.of t.α
  let f := algebraMap K R
  have hf (a) : ‖f a‖ ≤ ‖a‖ := (norm_algebraMap' _ _).le
  refine ⟨WB.map p f hf y, (WB.norm_map_le ..).trans_lt ?_, fun z => ?_⟩
  · obtain ⟨s, hs, h⟩ := t.deep
    have := WB.deep_of.mpr h
    rw [map_sub, map_natCast, Deep, norm_sub_rev] at this
    have hl : 0 < Real.log p := Real.log_pos
      (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
    exact this.trans_lt (by simpa using pRad_strictAnti p (div_pos hs hl))
  · have comp : (e z).toRingHom.comp f = RingHom.id _ := RingHom.ext fun a => (e z).commutes a
    have eq : loc z (WB.map p f hf y) = y := by
      rw [loc, ← WB.map_comp]
      simp only [comp, WB.map_id]
    change t.theta _ = _
    rw [eq]
    unfold y
    rw [map_sub, map_natCast, t.theta_alpha, sub_zero]

/-- Replace `[d] + y * p` by `[d] + y * b`, controlling the tail. -/
lemma peel (x b : W) (hb : ∀ z, θ t z b = p) :
    ∃ d y, (∀ z, θ t z (WB.teich p d + y) = θ t z x) ∧
      (∀ z, ‖loc z y‖ ≤ ‖loc z x‖ * ‖b‖) := by
  obtain ⟨d, y, h, le⟩ := split x
  refine ⟨d, y * b, fun z => ?_, fun z => ?_⟩
  · rw [h, map_add, map_add, map_mul, map_mul, hb, map_natCast]
  · rw [map_mul, norm_mul]
    exact mul_le_mul (le z) (loc_le ..) (norm_nonneg _) (norm_nonneg _)

/-- In a leading-term expansion, a bound for θ and for the tail also
bounds the leading term. -/
lemma leading {d : R} {y : W} {z : X} :
    ‖e z d‖ ≤ max ‖θ t z (WB.teich p d + y)‖ ‖loc z y‖ := by
  rw [← θ_teich (t := t)]
  conv_lhs => rw [← add_sub_cancel_right (WB.teich p d) y, map_sub]
  exact (norm_sub_le_max ..).trans (max_le_max_left _ (θ_le ..))

/-- Iterating the replacement shrinks the excess of the bounded Witt norm
over the θ-norm. Here both norms are measured at each sample. -/
lemma thin (x b : W) (hb : ∀ z, θ t z b = p) (h : ‖b‖ < 1) (n : ℕ) :
    ∃ y : W, (∀ z, θ t z y = θ t z x) ∧
      ∀ z, ‖loc z y‖ ≤ max ‖θ t z x‖ (‖x‖ * ‖b‖ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact ⟨x, fun _ => rfl, fun _ => (loc_le ..).trans (le_max_right ..)⟩
  | succ n ih =>
    obtain ⟨y, hy, ly⟩ := ih
    obtain ⟨d, u, hu, lu⟩ := peel t y b hb
    refine ⟨_, fun z => (hu z).trans (hy z), fun z => ?_⟩
    have g := (lu z).trans (mul_le_mul_of_nonneg_right (ly z) (norm_nonneg b))
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), mul_assoc, ← pow_succ] at g
    have l := g.trans (max_le_max (mul_le_of_le_one_right (norm_nonneg _) h.le) le_rfl)
    rw [map_add, loc_teich]
    refine (norm_add_le_max ..).trans (max_le ?_ l)
    rw [WB.norm_teich]
    refine (leading (t := t) (y := u)).trans ?_
    rw [hu, hy]
    exact max_le (le_max_left ..) l

/-- Iterate and then peel one last time. -/
lemma coarsen (x : W) {c : ℝ} (hc : 0 < c) :
    ∃ (r : ℝ) (d : R) (y : W),
      0 ≤ r ∧ r < 1 ∧ (∀ z, θ t z (WB.teich p d + y) = θ t z x) ∧
      ∀ z, ‖loc z y‖ ≤ max ‖θ t z x‖ c * r := by
  obtain ⟨b, h, hb⟩ := substitute (A := A) t
  have ht := Filter.Tendsto.const_mul ‖x‖ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) h)
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  obtain ⟨y, hy, ly⟩ := thin t x b hb h n
  obtain ⟨d, u, hu, lu⟩ := peel t y b hb
  exact ⟨_, d, u, norm_nonneg _, h, fun z => (hu z).trans (hy z), fun z =>
    (lu z).trans (mul_le_mul_of_nonneg_right
      ((ly z).trans (max_le_max le_rfl hn.le)) (norm_nonneg _))⟩

lemma shrink (x : W) (hx : ∀ z, ‖θ t z x‖ < 1) :
    ∃ y : W, ‖y‖ < 1 ∧ ∀ z, θ t z y = θ t z x := by
  obtain ⟨r, d, y, -, hr, eqn, le⟩ := coarsen t x one_pos
  have l (z) : ‖loc z y‖ ≤ r := by
    simpa only [max_eq_right (hx z).le, one_mul] using le z
  refine ⟨_, (norm_add_le_max ..).trans_lt
    (max_lt ?_ ((le_of_loc _ l).trans_lt hr)), eqn⟩
  rw [WB.norm_teich]
  refine norm_lt_one _ fun z => (leading (t := t) (y := y)).trans_lt ?_
  rw [eqn]
  exact max_lt (hx z) ((l z).trans_lt hr)

/-- A denominator bounded away from zero in all samples has
an invertible representative after peeling. -/
lemma invert (x : W) {c : ℝ} (hc : 0 < c) (hx : ∀ z, c ≤ ‖θ t z x‖) :
    ∃ y : W, IsUnit y ∧ ∀ z, θ t z y = θ t z x := by
  obtain ⟨r, d, y, hr₀, hr, eqn, le⟩ := coarsen t x hc
  have l (z) : ‖loc z y‖ ≤ ‖θ t z x‖ * r := (max_eq_left (hx z)) ▸ le z
  have high (z) : ‖θ t z x‖ ≤ ‖e z d‖ := by
    have l' := (θ_le t z y).trans_lt ((l z).trans_lt
      (mul_lt_of_lt_one_right (hc.trans_le (hx z)) hr))
    rw [← eqn, map_add] at l' ⊢
    rw [← θ_teich (t := t)]
    exact (le_max_iff.mp (norm_add_le_max ..)).resolve_right (not_le.mpr l')
  have hd : IsUnit d :=
    Wall.Roam.ban_unit (A := ⟨.of K A⟩) hc fun z => (hx z).trans (high z)
  obtain ⟨w, w_eq⟩ := (hd.map (WB.teich p)).exists_right_inv
  have g : ‖w * y‖ ≤ r := by
    refine le_of_loc _ fun z => ?_
    have a : ‖e z d‖ * ‖loc z w‖ = 1 := by
      rw [← WB.norm_teich (p := p), ← loc_teich, ← norm_mul,
        ← map_mul, w_eq, map_one, norm_one]
    rw [map_mul, norm_mul]
    calc
      _ ≤ ‖loc z w‖ * (‖θ t z x‖ * r) :=
        mul_le_mul_of_nonneg_left (l z) (norm_nonneg _)
      _ ≤ ‖loc z w‖ * (‖e z d‖ * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (high z) hr₀) (norm_nonneg _)
      _ = _ := by rw [← mul_assoc, mul_comm _ ‖e z d‖, a, one_mul]
  refine ⟨_, ?_, eqn⟩
  have hu : IsUnit (1 + w * y) := by
    rw [← sub_neg_eq_add]
    exact (Units.oneSub _ (by rw [norm_neg]; exact g.trans_lt hr)).isUnit
  have u := (hd.map (WB.teich p)).mul hu
  rwa [mul_add, mul_one, ← mul_assoc, w_eq, one_mul] at u

lemma ratio (a b : W) {c : ℝ} (hc : 0 < c) (hb : ∀ z, c ≤ ‖θ t z b‖)
    (hab : ∀ z, ‖θ t z a‖ < ‖θ t z b‖) :
    ∃ y : W, ‖y‖ < 1 ∧ ∀ z, θ t z a = θ t z y * θ t z b := by
  obtain ⟨u, hu, eu⟩ := invert t b hc hb
  obtain ⟨x, hx⟩ := hu.dvd (a := a)
  have e' (z) : θ t z a = θ t z x * θ t z b := by rw [hx, map_mul, eu, mul_comm]
  have sm (z) : ‖θ t z x‖ < 1 := by
    have := hab z
    rw [e', norm_mul] at this
    exact (mul_lt_mul_iff_left₀ (hc.trans_le (hb z))).mp
      (this.trans_eq (one_mul _).symm)
  obtain ⟨y, ly, ey⟩ := shrink t x sm
  exact ⟨y, ly, fun z => by rw [e', ey]⟩

local notation "V" => WittVector p (unitBall R)

/-- Evaluation at a classical point followed by evaluation at the tag. -/
@[expose] public def eval (z : X) (x : V) : unitBall (Untilt t.primitive) :=
  Untilt.eval t.primitive (WittVector.map (unitBall.map (Ban.eval z).toRingHom
    (Ban.norm_eval_le z)) x)

lemma θ_of (z : X) (x : V) :
    θ t z (WB.of x) = (eval t z x : Untilt t.primitive) := by
  change t.theta (loc z (WB.of x)) = _
  unfold loc
  rw [WB.map_of, t.theta_of]
  rfl

/-- Suppose the denominator is bounded away from zero. A ratio of norm
strictly less than 1 at every classical sample has a lift of uniformly
positive depth. -/
public theorem divide (a b : V) {c : ℝ} (hc : 0 < c)
    (hb : ∀ z, c ≤ ‖eval t z b‖)
    (hab : ∀ z, ‖eval t z a‖ < ‖eval t z b‖) :
    ∃ x : V, (∃ d > 0, x ∈ Tags.integralDepth p R d) ∧
      ∀ z, eval t z a = eval t z x * eval t z b := by
  obtain ⟨u, lu, h⟩ := ratio t (WB.of a) (WB.of b) hc
    (fun z => by rw [θ_of]; exact hb z) (fun z => by rw [θ_of, θ_of]; exact hab z)
  obtain ⟨x, rfl⟩ := (WB.norm_le_one_iff _).mp lu.le
  refine ⟨x, ?_, fun z => Subtype.ext ?_⟩
  · obtain ⟨r, l, r1⟩ := exists_between lu
    refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg ((norm_nonneg _).trans_lt l) r1),
      WB.deep_of.mp ?_⟩
    rw [Deep, neg_div, pRad_log p ((norm_nonneg _).trans_lt l)]
    exact l.le
  · have hz := h z
    rw [θ_of, θ_of, θ_of] at hz
    exact hz

end OAI.NumberTheory.Langlands.LatticeModifications.Setback.Divider
