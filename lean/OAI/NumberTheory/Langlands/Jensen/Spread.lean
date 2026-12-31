module

public import OAI.NumberTheory.Langlands.Jensen.TameDefs
public import OAI.NumberTheory.Langlands.Jensen.Curve
import OAI.NumberTheory.Langlands.Jensen.TameReg
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Uniform control of variation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}
  {E : Type*}

section

variable {X : E → Type*} {Y : E → Type*} [∀ e, MetricSpace (X e)] [∀ e, MetricSpace (Y e)]
  {x : (e : E) → K → X e} {y : (e : E) → K → Y e}

structure Spread (U : Set (BLine K)) (x : (e : E) → K → X e) : Prop where
  range (q) : q ∈ U → ∃ M, ∀ᶠ p in q.cn ×ˢ q.cn, ∀ e, dist (x e p.1) (x e p.2) ≤ M
  small (z) : pt z ∈ U → ∀ ε > 0, ∀ᶠ y in 𝓝 z, ∀ e, dist (x e y) (x e z) ≤ ε

namespace Spread

lemma const (a : (e : E) → X e) : Spread U (fun e _ => a e) where
  range _ _ := ⟨0, by simp⟩
  small _ _ ε hε := .of_forall fun _ _ => by simpa using hε.le

lemma mono (hx : Spread U x) {V} (hv : V ⊆ U) : Spread V x where
  range _ h := hx.range _ (hv h)
  small _ h := hx.small _ (hv h)

lemma of_le (hx : Spread U x)
    (h : ∀ e z w, dist (y e z) (y e w) ≤ dist (x e z) (x e w)) :
    Spread U y where
  range q hq :=
    let ⟨M, hm⟩ := hx.range q hq
    ⟨M, hm.mono fun _ hb e => (h ..).trans (hb e)⟩
  small z hz ε hε :=
    (hx.small z hz ε hε).mono fun _ hb e => (h ..).trans (hb e)

lemma of_add {Z : E → Type*} [∀ e, MetricSpace (Z e)] {w : (e : E) → K → Z e}
    (hx : Spread U x) (hy : Spread U y)
    (h : ∀ e z t, dist (w e z) (w e t) ≤ dist (x e z) (x e t) + dist (y e z) (y e t)) :
    Spread U w where
  range q hq :=
    let ⟨M, hm⟩ := hx.range q hq
    let ⟨N, hn⟩ := hy.range q hq
    ⟨M+N, (hm.and hn).mono fun _ hb e =>
      (h ..).trans (add_le_add (hb.1 e) (hb.2 e))⟩
  small z hz ε hε :=
    ((hx.small z hz _ (half_pos hε)).and (hy.small z hz _ (half_pos hε))).mono fun _ hb e =>
      (h ..).trans ((add_le_add (hb.1 e) (hb.2 e)).trans_eq (add_halves ε))

lemma of_bounds [∀ e, Zero (X e)]
    (hb : ∀ q ∈ U, ∃ M, ∀ᶠ z in q.cn, ∀ e, dist (x e z) 0 ≤ M)
    (hs : ∀ z, pt z ∈ U → ∀ ε > 0, ∀ᶠ y in 𝓝 z, ∀ e, dist (x e y) (x e z) ≤ ε) :
    Spread U x where
  range q hq := by
    obtain ⟨M, hm⟩ := hb q hq
    refine ⟨M+M, ?_⟩
    filter_upwards [tendsto_fst.eventually hm, tendsto_snd.eventually hm] with p h k
    exact fun e => (dist_triangle_right _ _ 0).trans (add_le_add (h e) (k e))
  small := hs

lemma of_reg {Z : Type*} [MetricSpace Z] [Zero Z] {w : K → Z} (hw : RegOn U w) :
    Spread U (fun _ : E => w) := by
  apply of_bounds
  · intro q hq
    obtain ⟨M, hm⟩ := hw.bounded q hq
    exact ⟨M, hm.mono fun _ h _ => h⟩
  · intro z hz ε hε
    exact (Metric.tendsto_nhds.mp (hw.cont z hz) ε hε).mono fun _ h _ => h.le

end Spread
end

variable {C : Ac} [Tensor C] [Rows C] {A B : Row C} {L : E → LMS C}
  {x : (e : E) → K → L e A} {y : (e : E) → K → L e B}

lemma UniformTameOn.spread (hx : UniformTameOn U x) : Spread U x :=
  .of_bounds (fun _ => hx.bound_dist) (fun _ hz _ => hx.cont_dist hz)

namespace Spread

lemma act (hx : Spread U x) (j : A.Iso B) :
    Spread U (fun e z => (L e).act j (x e z)) :=
  hx.of_le fun _ _ _ => ((L _).dist_act ..).le

lemma mul (hx : Spread U x) (hy : Spread U y) :
    Spread U (fun e z => (L e).mul (x e z) (y e z)) :=
  hx.of_add hy fun _ _ _ => (L _).dist_mul_le ..

lemma sum (hx : Spread U x) (hy : Spread U y) (h : A.Same B) :
    Spread U (fun e z => (L e).sum h (x e z) (y e z)) :=
  hx.of_add hy fun _ _ _ => ((L _).dist_sum_le ..).trans
    (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg))

lemma shift (hx : Spread U x) {h} (hh : RegOn U h) :
    Spread U (fun e z => shift (x e z) (h z)) := by
  refine hx.of_add (of_reg hh) fun e z t => ?_
  simpa only [BTMetric.dist_shift_shift, BTMetric.dist_shift_shift_self, LMS.mass,
    Real.sqrt_one, one_mul, Real.dist_eq] using
    dist_triangle (BT.shift (x e z) (h z)) (BT.shift (x e t) (h z)) (BT.shift (x e t) (h t))

lemma rank (hx : Spread U x) :
    Spread U (fun e z => rk (x e z)) :=
  hx.of_le fun e z t => by
    simpa [Real.dist_eq] using BTMetric.abs_rk_sub_le_dist (x e z) (x e t)

lemma gap (hx : Spread U x) (a : (e : E) → L e A) :
    Spread U (fun e z => gap (x e z) (a e)) := by
  refine hx.of_le fun e z t => ?_
  rw [gap_eq, gap_eq, dist_sub_right]
  refine le_trans ?_ (BTMetric.dist_sup_right_le _ _ (a e))
  simpa [Real.dist_eq] using BTMetric.abs_rk_sub_le_dist (x e z ⊔ a e) (x e t ⊔ a e)

end Spread
end OAI.NumberTheory.Langlands.Jensen
