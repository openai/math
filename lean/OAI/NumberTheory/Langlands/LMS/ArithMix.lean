module

public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithOptimizer
public import OAI.NumberTheory.Langlands.LMS.JAPI
public import OAI.NumberTheory.Langlands.RankedDegree
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.EN.IsHN
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Projection argument with fractional place-weights
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

open _root_.Filter EN

theorem Solar.Laws.increasing_diff
    {C : Ac} [Tensor C] [Rows C] {G L : LMS C} [G.Cone] {R : G.Solar L} (h : R.Laws)
    {A : Row C} {x y : G A} {z w : L A} (hx : x ≤ y) (hz : z ≤ w) :
    R.J y z - R.J x z ≤ R.J y w - R.J x w := by
  apply le_of_tendsto_of_tendsto ((h.J_seq y z).sub (h.J_seq x z))
    ((h.J_seq y w).sub (h.J_seq x w))
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hd := R.monotone _ (BTCone.dilate_mono t hx)
  have hd' := BTMetric.dist_sup_add_dist_inf (R (dilate t x)) (R (dilate t y)) w z
  rw [sup_eq_right.mpr hd, inf_eq_left.mpr hd, sup_eq_left.mpr hz,
    inf_eq_right.mpr hz] at hd'
  linarith only [hd']

variable {C : Ac.{0}} [Tensor C] [Rows C]

theorem productMetric (G : LMS C) [G.Cone] [G.Pure] : G.ProductMetric where
  shift := G.mul_shift
  dist_sq x x' y y' h h' := by rw [G.dist_mul_sq_of_pure, h, h']; ring
  interp := G.mul_interp
  dilate := G.mul_dilate

namespace ArithSetup

variable {V : Type} (D : ArithSetup C V)
variable {A B : Row C}

section
variable [JTheory.{0}]

theorem sunMap_J_eq [D.G.Cone] (p : RefSite V) (x : D.G A) (z : D.system p A) :
    (D.sunMap A p).J x z = (D.sunAt p).J x z :=
  ((D.sunAt p).laws.J_eq x z).symm

variable {D}

theorem Good.optimizer (h : D.Good) : D.Optimizer := by
  have := h.cone
  have := h.pure
  exact {
    toGood := h
    unique ha _ hs z _ := ((h.goodHeight ha).isHN_aug hs z).unique
    contraction ha _ hs u v := (h.goodHeight ha).dist_hn_aug hs u v
    productMetric := D.G.productMetric
    norm_act e x := by rw [← D.G.act_zero e, D.G.dist_act]
    J_act e p x z := by rw [sunMap_J_eq, sunMap_J_eq, (D.sunAt p).laws.J_act]
    J_mul p x y z w hz hw := by
      rw [sunMap_J_eq, sunMap_J_eq, sunMap_J_eq, (D.sunAt p).laws.J_mul, hz, hw]
      ring
    J_shift p x z t := by rw [sunMap_J_eq, sunMap_J_eq, (D.sunAt p).laws.J_shift_left]
    J_scalar p x t := by
      rw [sunMap_J_eq, (D.sunAt p).laws.J_shift_right, (D.sunAt p).laws.J_zero_right, zero_add]
    increasing_diff {_} p {_ _ _ _} hx hz := by
      simp only [sunMap_J_eq]
      exact (D.sunAt p).laws.increasing_diff hx hz }

end

theorem J_gen_eq [D.G.Cone] (x y : D.G A) :
    (D.sunMap A .gen).J x y = pairing x y :=
  (D.sunMap A .gen).J_eq_pairing x y

noncomputable abbrev base (s : Finset V) (z : ∀ v, D.L v A) : D.G A → EReal :=
  baseCost D.wt D.height (fun v => D.sunMap A (.loc v)) s z

variable {D}

theorem projects [D.G.Cone] [D.G.Pure]
    (hbase : ∀ {A B}, D.Neutral A → D.Neutral B → ∀ s (z : ∀ v, D.L v A)
      (w : ∀ v, D.L v B) (x : D.G (A * B)),
      D.base s (fun v => (D.L v).mul (z v) (w v)) (geoProj (D.G.productSet A B) x) ≤
        D.base s (fun v => (D.L v).mul (z v) (w v)) x) :
    D.Projects := by
  intro A B ha hb S hs z w x
  have hm := D.G.productMetric
  apply augCost_le_augCost hs _ _ _ (fun p y => y ∈ (D.system p).productSet A B)
  · exact fun v => ⟨0, (D.system _).zero_mem_productSet⟩
  · exact fun i => ⟨z i, w i, rfl⟩
  · intro y hy
    rw [J_gen_eq, J_gen_eq]
    exact hm.pairing_le (hm.proj _) hy
  intro s r hr
  choose u v e using hr
  rw [← funext e]
  exact hbase ha hb s u v x

open Topology
variable (D)

theorem concave_gen [D.G.Cone] (z : D.G A) :
    GeoConcaveOn Set.univ (fun x => (D.sunMap A .gen).J x z) := by
  constructor
  · exact fun _ _ _ _ _ _ _ => trivial
  · intro x _ y _ t ht ht'
    dsimp only
    erw [J_gen_eq, J_gen_eq, J_gen_eq]
    exact pairing_interp_ge x y z ht ht'

private theorem tendsto_add {ι : Type*} {l : Filter ι}
    {f g : ι → EReal} {x y : EReal} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (h : x ≠ ⊤ ∨ y ≠ ⊥) (h' : x ≠ ⊥ ∨ y ≠ ⊤) :
    Tendsto (fun i => f i + g i) l (𝓝 (x + y)) :=
  (EReal.continuousAt_add (p := (x, y)) h h').tendsto.comp (hf.prodMk_nhds hg)

theorem tendsto_base [D.G.Cone] {ι : Type*} {l : Filter ι} (s : Finset V)
    {z : ∀ v, D.L v A} {r : ι → ∀ v, D.L v A}
    (h : ∀ v, Tendsto (r · v) l (𝓝 (z v))) (x : D.G A) :
    Tendsto (fun i => D.base s (r i) x) l (𝓝 (D.base s z x)) := by
  simp only [base, baseCost, sub_eq_add_neg]
  refine tendsto_add tendsto_const_nhds (EReal.tendsto_coe.mpr ?_).neg (by simp) (by simp)
  refine tendsto_finsetSum _ fun v _ => tendsto_const_nhds.mul ?_
  exact (((D.sunMap A (.loc v)).continuous_J continuous_const continuous_id').tendsto _).comp (h v)

lemma supermodular_of_tendsto {ι X : Type*} {l : Filter ι} [l.NeBot] [Lattice X]
    {f : X → EReal} {g : ι → X → EReal} (ht : ∀ x, Tendsto (g · x) l (𝓝 (f x)))
    (hn : ∀ x, f x ≠ ⊤) (h : ∀ i, Supermodular (g i)) : Supermodular f := by
  have ht' (x y) := tendsto_add (ht x) (ht y) (.inl <| hn x) (.inr <| hn y)
  exact fun x y => le_of_tendsto_of_tendsto' (ht' x y) (ht' ..) (fun i => h i x y)

theorem eGeoConvex_of_tendsto {ι X : Type*} {l : Filter ι} [l.NeBot] [MetricSpace X]
    {f : X → EReal} {g : ι → X → EReal} (h : ∀ x, Tendsto (g · x) l (𝓝 (f x)))
    (hc : ∀ i, EGeoConvex (g i)) : EGeoConvex f := by
  intro x a hx y b hy t ht ht'
  suffices hs : ∀ ε : ℝ, 0 < ε →
      f (interp x y t) ≤ ((1 - t) * a + t * b + ε : ℝ) by
    have hi : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    rw [← add_zero ((1 - t) * a + t * b)]
    exact ge_of_tendsto (EReal.tendsto_coe.mpr <| tendsto_const_nhds.add hi)
      (eventually_mem_nhdsWithin.mono hs)
  intro ε hε
  have he (z) (c : ℝ) (hz : f z ≤ c) : ∀ᶠ i in l, g i z ≤ ↑(c + ε) :=
    (h z).eventually <| ge_mem_nhds (hz.trans_lt <| EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [show (1 - t) * a + t * b + ε = (1 - t) * (a + ε) + t * (b + ε) by ring]
  apply le_of_tendsto (h _)
  filter_upwards [he x a hx, he y b hy] with i hx hy
  exact hc i hx hy ht ht'

end ArithSetup
end OAI.NumberTheory.Langlands.LMS
