module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ProfileBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShortRoutes
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Chop

/-!
# Closing the H-norm estimate

Given
* a distance payout at marked points prepared with short excursions,
* scalar transport of distances to parallel anchors (allowing the point
  of evaluation and the initial point to be far apart),
* cap condition,

we get the whole `ProfileBounds` statement.
This is the exhaustion closure of Prop H.10.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter _root_.Topology Arena

variable [Digit]
variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
variable {α : Type} {B : Batch α} {I : Type} [Fintype I] [DecidableEq I]

def extreme (t : Therm) (hot : Bool) : ℝ := if hot then t.u else t.l

def oppositeVolume (I : Type) (K : Region) (hot : Bool) : ℝ :=
  width (Keys I (if hot then K.low 0 else K.high 0))

def Stands (P : MarkedLines T) : Prop :=
  ∀ (z : T) (x : P.Y), P.base x = z → ∃ s : HyperbolicMarking P z, s.atMark = x

namespace ArchChart

variable {b : MarkedBlock P I}
variable (E : ArchChart b) (k : LogScale B.U) (t : Therm) (f : Bank B P I)

def Endorses : Prop :=
  ∀ (R : ℝ) (D : ℕ), ∀ ε > (0 : ℝ),
    ∀ᶠ j in B.U, ∀ (K : Region), width (Keys I K) ≤ R * Real.log (k.height j) →
      ∀ {z : T} (s : HyperbolicMarking P z) (hot : Bool) (M : Matrix I I ℤ),
        M.det ≠ 0 → (∀ i j, (M i j).natAbs ≤ D) →
        (∀ i, E.Excursion D s hot (M.col i)) →
        t.width * √(oppositeVolume I K hot) ≤
          dist (f j K s.atMark) ((B.arena j).anchor _ (extreme t hot)) +
          ε * √(Real.log (k.height j))

def Transfers : Prop :=
  ∀ (D : ℝ), ∀ ε > (0 : ℝ),
    ∀ᶠ j in B.U, ∀ (K : Region) (x y : P.Y), P.base x = P.base y →
      P.Admits D (k.height j) x → P.Admits D (k.height j) y →
      1 ≤ dist (P.z x) (P.z y) →
      ∀ c : ℝ,
        dist (f j K y) ((B.arena j).anchor _ c) ≤
          dist (f j K x) ((B.arena j).anchor _ c) + ε * √(Real.log (k.height j))

variable {E k t f}

theorem resolution (tr : B.Trace k) (st : Stands P) (hp : P.Punctured)
    {N : ℕ} (h : E.Plays N) (hw : 0 < t.width)
    (hc : ∀ j K x, Caps t.l t.u (f j K x))
    (hen : E.Endorses k t f) (hf : Transfers k f) :
    ProfileBounds k t f := by
  intro s hs D
  obtain ⟨p,hp',u,hu,hfan⟩ := mem_prod_iff.mp (h.shortRoutes hp (D+1) hs)
  obtain ⟨n,hn⟩ := Filter.nonempty_of_mem hp'
  refine ⟨u,hu,fun ε he => ?_⟩
  let L := √D + 1
  let d := ε / (2*L)
  let e := t.width * d / 2
  have Lp : 0 < L := by unfold L; positivity
  have dp : 0 < d := by unfold d; positivity
  have ep : 0 < e := by unfold e; positivity
  filter_upwards [hen D n _ ep, hf (max D n) _ ep] with j en ft K w x hxu hx
  obtain ⟨y, hy, far, sm, ball, rounds⟩ := hfan (show (n, P.base x) ∈ p ×ˢ u from ⟨hn,hxu⟩)
  have ay : P.Admits n (k.height j) y := by
    refine ⟨sm, ?_⟩
    rw [hy]
    refine (Metric.ball_subset_ball ?_).trans ball
    gcongr
    rw [neg_mul, neg_le_neg_iff]
    exact le_mul_of_one_le_right (by positivity) (tr.one_lt j).le
  have sep : 1 ≤ dist (P.z x) (P.z y) := by
    rw [dist_comm, dist_eq_norm]
    linear_combination far + hx.small + norm_sub_norm_le (P.z y) (P.z x)
  specialize ft K x y hy.symm (hx.mono (tr.pos j).le (le_max_left ..))
    (ay.mono (tr.pos j).le (le_max_right ..)) sep
  obtain ⟨a,ha⟩ := st _ y hy
  let r := √(Real.log (k.height j))
  have bound (hot : Bool) : t.width * √(oppositeVolume I K hot) ≤
      dist (f j K x) ((B.arena j).anchor _ (extreme t hot)) + t.width * (d*r) := by
    obtain ⟨M,det,bm,exc⟩ := rounds a ha hot
    have q := en K w a hot M det bm exc
    rw [ha] at q
    specialize ft (extreme t hot)
    unfold r e at *
    linear_combination q + ft
  have W : width (Keys I K) =
      oppositeVolume I K true + width (Keys I (K.high 0)) :=
    (width_congr (K.chop (I × Bool) 0)).trans (width_prod ..)
  rw [show ε * Real.log (k.height j) = 2 * (L*r) * (d*r) by
    rw [show ε = 2*L*d from (mul_div_cancel₀ _ (by positivity)).symm,
      ← Real.sq_sqrt (tr.log_pos j).le]; unfold r; ring]
  refine Payout.of_dist (hc ..) (width_nonneg _) ?_ ?_ (by unfold r; positivity) (bound false) ?_
  · rw [W]; exact le_add_of_nonneg_left (width_nonneg _)
  · apply (Real.sqrt_le_sqrt w).trans
    rw [Real.sqrt_mul' _ (tr.log_pos j).le]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
  · rw [W, add_sub_cancel_right]
    exact bound true

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
