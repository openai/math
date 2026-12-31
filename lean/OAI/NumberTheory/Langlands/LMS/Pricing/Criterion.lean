module

public import OAI.NumberTheory.Langlands.LMS.Pricing.Penalty
import OAI.NumberTheory.Langlands.Tits.TitsShift
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Proof of the comparison criterion

Show that local fees and generic fees survive, using a window (late
ticks, with references translated along them). Local survival uses
the assumed upper bound on the rate to obtain a Tits pairing equality;
in turn this gives tangency which kills the ray-square penalty.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

open _root_.Filter
open scoped Topology
universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type*} {G L : LMS C}
  {A B : Row C} {h : A.Same B} {x y : G h.sum}

private def nullScore (G : LMS C) : Score G where
  s _ _ _ := 0
  sum _ _ _ _ _ _ _ _ _ := by simp
  mul _ _ _ _ _ _ _ := rfl

private theorem trivial_survival :
    Survives h x y (fun _ _ => 0) (fun _ => 0) := by
  intro _ _ ε he
  use nullScore G
  simp [nullScore, he.le]
  exact ⟨0, le_rfl⟩

private theorem bounded_linear {r b : ℝ} (h : ∀ s, 0 ≤ s → s * r ≤ b) : r ≤ 0 := by
  by_contra! hr
  have hb : 0 ≤ b := by simpa only [zero_mul] using h 0 le_rfl
  have := h ((b + 1) / r) (by positivity)
  rw [div_mul_cancel₀ _ hr.ne'] at this
  linarith only [this]

variable [G.Cone] [JTheory.{u}] (R : G.Solar L)

def Flat (u d : G A) : Prop :=
  pairing (R.dir u) (R.dir d) = pairing u d

private theorem slope (u d : G A) (z : L A) {s : ℝ} (hs : 0 ≤ s) :
    R.J u z + s * pairing (R.dir u) (R.dir d) ≤ R.J u (R.flow d z s) := by
  simp only [R.laws.J_eq, Solar.flow]
  linarith only [(R.dir u).busemann_ray_le (R.dir d) z hs,
    (R.dir u).busemann_add 0 z ((R.dir d).ray z s)]

theorem flat_of_bound {u d : G A} {b : ℝ}
    (h : ∀ s, 0 ≤ s → R.J u (R (dilate s d)) - pairing u (dilate s d) ≤ b) :
    Flat R u d := by
  refine le_antisymm ?_ ((R.laws.dir_cone _).pairing_le (R.laws.dir_norm d) u)
  refine sub_nonpos.mp (bounded_linear (b := b) fun s hs => ?_)
  have sl := slope R u d 0 hs
  rw [R.laws.J_zero_right, Solar.flow, R.laws.dir_ray, zero_add] at sl
  rw [mul_sub, ← pairing_dilate_right u d hs]
  exact (sub_le_sub sl le_rfl).trans (h s hs)

theorem home_flat (u d : G A) : Flat (home G) u d :=
  flat_of_bound (b := 0) _ (fun _ _ => by rw [home_eq]; exact (sub_self _).le)

def needle (G : LMS C) (h : A.Same B) : G h.sum := tick h (-1)

private theorem small (link : Link h x y)
    (hx : Flat R x (needle G h)) (hy : Flat R y (needle G h))
    (z : L h.sum) (t) (ht : 0 ≤ t) :
    Tendsto (fun s => swing R x y (R.flow (needle G h) z s) t) atTop (𝓝 0) :=
  Tits.tangency_map (R.laws.dir_cone _) (R.laws.dir_norm _) hx hy z ht link.limit

omit [G.Cone] [JTheory] in
private theorem flow_tick (flow : R.FlowLaws) (a : L A) (b : L B) {s : ℝ} (hs : 0 ≤ s) :
    R.flow (needle G h) (L.sum h a b) s = L.sum h (shift a (-s)) b := by
  have hb := flow.scalar b 0 hs
  rw [shift_zero, mul_zero, shift_zero] at hb
  rw [needle, tick, flow.sum, flow.scalar a _ hs, mul_neg_one, hb]

private theorem exact_split (link : Link h x y) (flow : R.FlowLaws)
    (a : L A) (b : L B) {s : ℝ} (hs : 0 ≤ s) :
    R.J y (R.flow (needle G h) (L.sum h a b) s) =
      R.J y (L.sum h a b) + s * pairing y (needle G h) := by
  obtain ⟨v, w, rfl⟩ := link.split
  apply mul_left_cancel₀ h.sum.dim_ne_zero
  rw [mul_add, mul_left_comm _ s, ← home_eq, flow_tick R flow a b hs, R.laws.J_sum,
    R.laws.J_shift_right, R.laws.J_sum, needle, tick,
    (home G).laws.J_sum, (home G).laws.J_shift_right,
    (home G).laws.J_zero_right, (home G).laws.J_zero_right]
  ring

theorem needle_dilate (fh : (home G).FlowLaws) {s : ℝ} (hs : 0 ≤ s) :
    dilate s (needle G h) = tick h (-s) := by
  have := flow_tick (home G) (h := h) fh 0 0 hs
  rw [G.sum_zero_zero, Solar.flow, (home G).laws.dir_ray] at this
  exact this

theorem survival_local (link : Link h x y) (fh : (home G).FlowLaws)
    (flow : R.FlowLaws) (hx : Flat R x (needle G h)) (hy : Flat R y (needle G h))
    {z} (hz : ∃ a b, z = L.sum h a b) :
    Survives h x y (fun u m => R.J u (R m)) (fun u => R.J u z) := by
  have hw : Window R R.J x y (R.J x z - R.J y z) (R.flow (needle G h) z) := by
    refine ⟨?_, small R link hx hy z⟩
    obtain ⟨a, b, rfl⟩ := hz
    filter_upwards [eventually_ge_atTop 0] with s hs
    have sl := slope R x (needle G h) (L.sum h a b) hs
    have eq : pairing (R.dir x) (R.dir (needle G h)) = pairing y (needle G h) :=
      Eq.trans hx link.pair
    rw [eq] at sl
    linarith only [sl, exact_split R link flow a b hs]
  refine Window.survives (p := fun u => R.J u z) hw flow (stable_J R)
    (trace_solar R) ⟨dist z 0, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [← needle_dilate fh hs, ← R.laws.dir_ray]
  exact (R.dir _).ray_dist_le z 0 s

omit [JTheory] in
private theorem advance {w : ℝ} (hw : 0 < w) : Tendsto (fun t => w * t) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (b / w)).mono
    fun _ h => (div_le_iff₀' hw).mp h

namespace Desk

variable [PushLaws G] (D : Desk G I) {s : Finset I}

omit [JTheory] in
private theorem trace_edge : Trace (D.edge s) := by
  refine ⟨D.edge_sum _, D.edge_mul _, fun r _ => ⟨D.w s * r, ?_⟩⟩
  intro A m n hmn
  unfold edge push
  refine (dist_coneAdd_le ..).trans ?_
  rw [dist_self, zero_add, dist_dilate _ _ (D.nonneg s)]
  exact mul_le_mul_of_nonneg_left hmn (D.nonneg s)

theorem survival_core (link : Link h x y) (fh : (home G).FlowLaws) (hs : D.base ⊆ s) :
    Survives h x y (D.core s) (fun u => (home G).J u (D.p _)) := by
  rcases (D.nonneg s).eq_or_lt with hw | hw
  · have hp : D.p = 0 := by
      rcases D.cases with hp | ⟨hne, _⟩
      · exact hp
      · have : 0 < D.w s := Finset.sum_pos (fun i _ => D.pos i) (hne.mono hs)
        exact (this.ne hw).elim
    unfold core edge push
    simp only [hp, ← hw, zero_dilate, Section.zero_apply, coneAdd_zero,
      (home G).laws.J_zero_right, sub_self]
    exact trivial_survival
  · let k {A} (u : G A) := (home G).J u (D.p A)
    have win : Window (home G) (fun u z => k u - (home G).J u z) x y (k x - k y)
        (fun t => (home G).flow (needle G h) 0 (D.w s * t)) := by
      constructor
      · filter_upwards [eventually_ge_atTop 0] with t ht
        have htt := mul_nonneg hw.le ht
        rw [Solar.flow, (home G).laws.dir_ray, home_eq, home_eq,
          show home G = Solar.refl G from rfl, Solar.refl_apply,
          pairing_dilate_right _ _ htt, pairing_dilate_right _ _ htt,
          needle, link.pair, sub_sub_sub_cancel_right]
      · intro t ht
        exact (small _ link (home_flat ..) (home_flat ..) 0 t ht).comp (advance hw)
    refine Window.survives (p := k) (f := fun u z => k u - (home G).J u z)
      (b := D.edge s) win fh (Stable.sub (stable_J _) k) D.trace_edge
      ⟨dist (D.p h.sum) 0, ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Solar.flow, (home G).laws.dir_ray, ← dilate_dilate _ hw.le ht, needle_dilate fh ht,
      dist_comm]
    exact (dist_coneAdd_right ..).le

variable (fh : (home G).FlowLaws)
include fh

omit [PushLaws G] in
private theorem get_flat (u : G h.sum) {i} (hi : i ∈ s)
    (bound : ∃ c, ∀ t, D.rate s u (tick h t) ≤ c) : Flat (D.R i) u (needle G h) := by
  obtain ⟨b, hb⟩ := D.bounded_extra s hi u bound
  refine flat_of_bound (b := b) _ (fun t ht => ?_)
  rw [needle_dilate fh ht]
  exact hb _

theorem criterion [G.Pure] (flows : ∀ i, (D.R i).FlowLaws) : D.Criterion := by
  intro s hs A B h x y link bound z hz
  refine D.compare s link (D.combine s z (D.survival_core link fh hs) ?_)
  intro i hi
  exact survival_local _ link fh (flows i) (D.get_flat fh x hi bound)
    (D.get_flat fh y hi ⟨0, fun _ => (D.rate_tick s link _).le⟩) (hz i)

end Desk
end OAI.NumberTheory.Langlands.LMS.Pricing
