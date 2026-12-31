module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Meter transport on charts

On one leg, prices at a matched tuple see a translate by the pose on
that leg. Thus prices at identity are universal (for one leg); estimates
on many legs follow by Cauchy. We also record the transport under shift,
including readings over larger rings.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open TimeGroup CategoryTheory Forms Filter Topology

variable {k : Type} [Field k] {n n' : ℕ} {K L : Kit k}
variable {b : Bunch K.G.Z n} {c : Bunch L.G.Z n'}

namespace Kit.Valid

variable (h : K.Valid)
include h

lemma leg_tr (p i) {x} (hx : x ∈ K.legAlg b i) :
    K.eval b p x = K.s.tr (p i) (K.eval b 1 x) := by
  let q : K.Pose n := fun _ => 1 * p i
  trans K.eval b q x
  · exact hx (one_mul _).symm
  · exact (h.op.read x).equivariant 1 (p i)

lemma rat_div {x y} (hx : K.s.rat x) (hy : K.s.rat y) (hu : IsUnit y) :
    K.s.rat (x * Ring.inverse y) := by
  have := h.play
  exact K.s.mul.rat hx
    ((K.s.inverse (Ring.mul_inverse_cancel _ hu) (Ring.inverse_mul_cancel _ hu)).rat hy)

lemma tr_div {x y} (hx : K.s.rat x) (hy : K.s.rat y) (hu : IsUnit y)
    (z) (hu' : IsUnit (K.s.tr z y)) :
    K.s.tr z x * Ring.inverse (K.s.tr z y) = K.s.tr z (x * Ring.inverse y) := by
  have := h.play
  apply hu'.mul_left_inj.mp
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu', mul_one,
    ← K.s.mul.tr z (h.rat_div hx hy hu) hy, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

end Kit.Valid

variable [Points k] {m : Metering K} {m' : Metering L}

namespace Metering.Valid

variable (h : m.Valid)
include h

theorem shadow_leg (p i) {x} (hx : x ∈ K.leg b i) :
    m.shadow b p x = K.H.pull (p i) (m.shadow b 1 x) := by
  obtain ⟨x,rfl⟩ := hx
  rw [shadow, shadow, ← h.vmap_comp _ (h.strict b _), ← h.vmap_comp _ (h.strict b _)]
  refine h.vmap_tr _ _ _ ?_ ?_ _
  · exact fun _ => h.strict ..
  · exact fun y => h.leg_tr p i (x := y.val) y.property

variable [Points.HeightAPI k]

lemma q_leg (p : ℕ → K.Pose n) {r : Reading k K.R (K.A b)} (hr : r.OK K.meter)
    (he : ∀ j, r.eval j = K.eval b (p j)) (i) {x} (hx : x ∈ K.leg b i)
    {u} (hu : Tendsto (fun j => scale (p j i) / r.weight j) (hyperfilter ℕ) (𝓝 u)) :
    r.q K.meter x = u * K.q b 1 x := by
  have := h.regular
  have : K.meter.Carries K.meter.height := h.total
  obtain ⟨x,rfl⟩ := hx
  rw [Kit.q, ← hr.q_hom, ← (h.fixed b 1).q_hom]
  refine Reading.Scales.q (hr.comp _) ((h.fixed b 1).comp _) ?_ x
  have hpos : 0 ≤ u :=
    ge_of_tendsto' hu fun _ => div_nonneg (scale_pos _).le (hr.pos _).le
  refine (hr.comp _).scales_of_eq ((h.fixed b 1).comp _) hpos hu ?_
  intro j x y
  change IsUnit (r.eval j y.val) → IsUnit (K.eval b 1 y.val) →
    K.s.height (r.eval j x.val * Ring.inverse (r.eval j y.val)) / r.weight j =
      _ * (K.s.height (K.eval b 1 x.val * Ring.inverse (K.eval b 1 y.val)) / 1)
  have := h.play
  rw [he, h.leg_tr _ _ y.property, h.leg_tr _ _ x.property]
  intro hy' hy
  have hx := (h.strict b 1 x.val).rat
  have hyr := (h.strict b 1 y.val).rat
  rw [h.tr_div hx hyr hy _ hy', K.s.height_tr _ (h.rat_div hx hyr hy), div_one, mul_div_right_comm]

lemma q_pose_leg (p i) {x} (hx : x ∈ K.leg b i) :
    K.q b p x = scale (p i) * K.q b 1 x :=
  h.q_leg (fun _ => p) (h.fixed b p) (fun _ => rfl) i hx
    (by simp)

theorem q_le [NeZero n] (p : ℕ → K.Pose n) (x : K.Raw b) :
    (K.reading b p).q K.meter (K.total b x) ≤ ‖(m.marking b).point x‖^2 := by
  let t i j := scale (p j i) / K.weight (p j)
  let u i := Reading.ultralim (t i)
  have ht (i j) : 0 ≤ t i j := div_nonneg (scale_pos _).le (K.weight_nonneg _)
  have hlim (i) : Tendsto (t i) (hyperfilter ℕ) (𝓝 (u i)) :=
    Reading.tendsto_ultralim (ht i) fun _ => (div_le_one (K.weight_pos _)).mpr (K.le_weight ..)
  have hu (i) := ge_of_tendsto' (hlim i) (ht i)
  have hsum : ∑ i, u i = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => hlim i) ?_
    have ht (j) : ∑ i, t i j = 1 := by
      unfold t
      rw [← Finset.sum_div]
      exact div_self (K.weight_pos _).ne'
    simp [ht]
  let q := (K.reading b p).q K.meter
  have he (i) : ‖q.of (x.1 i)‖ = Real.sqrt (u i) * ‖(m.marking b).point x i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (hu i), Marking.point_apply, h.norm_sq, q.norm_of_sq]
    exact h.q_leg p (h.reading b p) (fun _ => rfl) i (x.2 i) (hlim i)
  change q _ ≤ _
  rw [← q.norm_of_sq, Kit.total_apply, map_sum, PiLp.norm_sq_eq_of_L2]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp_rw [he]
  exact (Finset.sum_mul_sq_le_sq_mul_sq ..).trans (by simp [Real.sq_sqrt (hu _), hsum])

end Metering.Valid

namespace Metering

variable {B C : CommAlgCat.{0} k} {r : Reading k K.R B} {r' : Reading k L.R C}

/-- Meter ratio. -/
def ratio (r : Reading k K.R B) (r' : Reading k L.R C) : ℝ :=
  Reading.ultralim (fun j => r.weight j / r'.weight j)

/-- Compatibility of readings up to wire map. -/
structure Compares (r : Reading k K.R B) (r' : Reading k L.R C)
    (g : B ⟶ C) (f : K.R →ₐ[k] L.R) (c : ℝ) : Prop where
  eval (j x) : r'.eval j (g x) = f (r.eval j x)
  ok : r.OK K.meter
  ok' : r'.OK L.meter
  weight (j) : r.weight j ≤ c * r'.weight j

variable {g : B ⟶ C} {f : K.R →ₐ[k] L.R} {cst : ℝ}

namespace Compares

variable (h : Compares r r' g f cst)
include h

omit [Points k] in
theorem lim :
    Tendsto (fun j => r.weight j / r'.weight j) (hyperfilter ℕ) (𝓝 (ratio r r')) :=
  Reading.tendsto_ultralim (fun j => div_nonneg (h.ok.pos j).le (h.ok'.pos j).le)
    (fun j => (div_le_iff₀ (h.ok'.pos j)).mpr (h.weight j))

omit [Points k] in
theorem nonneg : 0 ≤ ratio r r' :=
  ge_of_tendsto' h.lim fun j => div_nonneg (h.ok.pos j).le (h.ok'.pos j).le

omit [Points k] in
theorem le : ratio r r' ≤ cst :=
  le_of_tendsto' h.lim fun j => (div_le_iff₀ (h.ok'.pos j)).mpr (h.weight j)

variable (v : m.Valid) (v' : m'.Valid)
include v v'

theorem scales {fee fee'} (a : K.meter.Carries fee) (a' : L.meter.Carries fee')
    (hf : ∀ x, K.s.rat x → fee' (f x) = fee x) :
    (r'.comp g.hom).Scales fee' r fee (ratio r r') := by
  have := v.regular
  have := v'.regular
  apply (h.ok'.comp _).scales_of_eq h.ok h.nonneg h.lim
  intro j x y _ hy
  change fee' (r'.eval j (g x) * Ring.inverse (r'.eval j (g y))) / r'.weight j = _
  have he : Ring.inverse (f (r.eval j y)) = f (Ring.inverse (r.eval j y)) := by
    apply (hy.map f).mul_left_inj.mp
    rw [Ring.inverse_mul_cancel _ (hy.map f), ← map_mul, Ring.inverse_mul_cancel _ hy, map_one]
  rw [h.eval, h.eval, he, ← map_mul,
    hf _ (v.rat_div (h.ok.rat ..) (h.ok.rat ..) hy)]
  have := h.ok.pos j
  field_simp

variable {i : K.H →ₗᵢ[ℂ] L.H} (w : m.Compat m' f i)
include w

theorem perp (D) :
    r'.beta m'.perp (Trop.map g.hom D) = ratio r r' * r.beta m.perp D := by
  have := v.regular
  have := v'.regular
  have := v.transverse
  have := v'.transverse
  rw [← h.ok'.beta_comp]
  exact (h.scales v v' v.transverse v'.transverse fun _ => w.perp).beta
    (h.ok'.comp g.hom) h.ok D

/-- Transfer a nonnegative absolute price estimate. -/
theorem perp_le {D t} (hD : r.beta m.perp |D| ≤ t) :
    r'.beta m'.perp |Trop.map g.hom D| ≤ cst * t := by
  rw [← Trop.map_abs, h.perp v v' w]
  exact mul_le_mul h.le hD (map_nonneg _ (abs_nonneg _)) (h.nonneg.trans h.le)

theorem q [Points.HeightAPI k] (x) :
    r'.q L.meter (Phi.map g x) = ratio r r' * r.q K.meter x := by
  have := v.regular
  have := v'.regular
  have : K.meter.Carries K.meter.height := v.total
  have : L.meter.Carries L.meter.height := v'.total
  rw [← h.ok'.q_hom]
  exact Reading.Scales.q (h.ok'.comp _) h.ok
    (h.scales v v' v.total v'.total fun _ => w.height) x

end Compares
end Metering

namespace Shift.Metered

variable {r : Shift K L b c} (h : r.Metered m m') (v : m.Valid) (v' : m'.Valid)
include h v v'

theorem q [Points.HeightAPI k] (p x) :
    L.q c p (Phi.map r.f x) = K.q b (r.act p) x := by
  have cmp : Metering.Compares (K.fixed b (r.act p)) (L.fixed c p) r.f r.wire 1 :=
    ⟨fun _ => r.eval p, v.fixed .., v'.fixed .., fun _ => le_of_eq (one_mul _).symm⟩
  have e := tendsto_nhds_unique cmp.lim (show Tendsto _ _ (𝓝 1) by simp)
  simpa only [e, one_mul] using cmp.q v v' h x

theorem shadow (p x) : m'.shadow c p (Phi.map r.f x) =
    r.includeH (m.shadow b (r.act p) x) := by
  have e : (L.eval c p).comp r.f.hom = r.wire.comp (K.eval b (r.act p)) :=
    AlgHom.ext (r.eval p)
  rw [Metering.shadow, ← v'.vmap_comp _ (v'.strict c p), e]
  exact h.vmap _ (v.strict _ _) (fun _ => by rw [← r.eval]; exact v'.strict ..) x

theorem marked [Points.HeightAPI k] :
    r.IsMarked (m.marking b) (m'.marking c) := by
  intro i x hx y
  rw [v'.dist_sq, v.dist_sq, h.q v v', h.shadow v v', Route.act_one,
    v.q_pose_leg _ i hx, v.shadow_leg _ i hx]
  change _ - ‖r.pull i _‖ ^ 2 + dist (r.pull i _) (r.pull i _) ^ 2 = _
  rw [dist_eq_norm, ← map_sub, Route.pull_norm_sq, Route.pull_norm_sq, dist_eq_norm]
  ring

end Shift.Metered
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
