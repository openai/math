module

public import OAI.NumberTheory.RankCircuits.PF.Ray

/-!
# Low-pass value
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]
 [NumberField K] [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry]


namespace Atlas

variable (M : Atlas S) (x y z : Bag S K)

abbrev F (x : Bag S K) := M.V (cold K) 0 x

def germ (x : Bag S K) := ⨅ r : Factor, M.F (x.scale r)

lemma F_diff (r : Factor) :
    ∃ p : (cold K).Rep S 0, M.F (x.scale r) - M.F (y.scale r) ≤
      (cold K).profile p x - (cold K).profile p y := by
  obtain ⟨p,hp⟩ := M.diff .base (x.scale r) (y.scale r)
  have h : 0 = (0 : ℝ) / r.val := by cash
  rw [Air.zoom_eq _ .base _ _ h,Air.zoom_eq _ .base _ _ h] at hp
  exact ⟨_,hp⟩

lemma germ_le (r) : M.germ x ≤ M.F (x.scale r) := by
  apply ciInf_le _ r
  obtain ⟨b,hb⟩ := Air.bounded x .base
  refine ⟨-b,?_⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨p,hp⟩ := M.F_diff 0 x t
  change M.V _ _ 0 - _ ≤ _ at hp
  rw [M.V_zero .base,map_zero] at hp
  cash [hb p]


lemma germ_diff {b : ℝ} (h : ∀ p : (cold K).Rep S 0,
    (cold K).profile p x - (cold K).profile p y ≤ b) :
    M.germ x - M.germ y ≤ b := by
  rw [sub_le_comm]
  apply le_ciInf
  intro r
  obtain ⟨p,hp⟩ := M.F_diff x y r
  cash [M.germ_le x r,h p]

lemma F_mono {r r' s s' : Factor} (hr : r ≤ r') (hs : s ≤ s') :
    M.F (x.scale r + y.scale s) ≤ M.F (x.scale r' + y.scale s') := by
  obtain ⟨p,hp⟩ := M.diff .base (x.scale r + y.scale s) (x.scale r' + y.scale s')
  rw [map_add,map_add] at hp
  exact sub_nonpos.mp (hp.trans (sub_nonpos.mpr (add_le_add
    (ray_mono x hr p) (ray_mono y hs p))))

lemma mixed {I : Type*} {l : Filter I} {r s : I → Factor}
    (hr : Tendsto (fun i => (r i).val) l (𝓝 0))
    (hs : Tendsto (fun i => (s i).val) l (𝓝 0)) :
    Tendsto (fun i => M.F (x.scale (r i) + y.scale (s i))) l (𝓝 (M.germ (x+y))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    apply Eventually.of_forall
    intro i
    have h := M.germ_le (x+y) (min (r i) (s i))
    rw [Bag.scale_add] at h
    exact hb.trans_le (h.trans (M.F_mono x y (min_le_left ..) (min_le_right ..)))
  intro b hb
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt hb

  rw [Bag.scale_add] at ht
  filter_upwards [hr.eventually (ge_mem_nhds t.pos),hs.eventually (ge_mem_nhds t.pos)] with i h k
  exact ht.trans_le' (M.F_mono x y h k)

omit [OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry] in
private lemma drip : Tendsto (fun t : Factor => t.val) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun t => h.trans t.pos, fun b hb => ?_⟩
  exact eventually_lt_atBot (⟨b,hb⟩ : Factor)

lemma germ_scale (r : Factor) : M.germ (x + y.scale r) = M.germ (x + y) := by
  have d : Tendsto (fun t : Factor => (t.prod r).val) atBot (𝓝 0) := by
    simpa using! drip.mul_const r.val
  refine tendsto_nhds_unique (M.mixed _ _ drip drip) ?_
  simpa only [Bag.scale_prod] using M.mixed x y drip d

end Atlas

def Bag.returned (w : Place K) (x : Bag S K) := x.pay (compRate w 1)

abbrev Sky (S : Scene) (K : Type) [Field K] [NumberField K] :=
  ∀ w : Place K, (warm w).Rep S 1

def report (p : Sky S K) (w : Place K) : Bag S K →+ ℝ :=
  (warm w).profile (p w)

namespace Atlas
variable (M : Atlas S) (x y z : Bag S K)


lemma warm_compare :
    ∃ C, ∀ (w : Place K) (t u : Factor), u.val = t.val*t.val → ∀ z,
      ∃ p : (warm w).Rep S 1,
        M.V (warm w) u.val (x.scale t + y.scale u) -
        (M.F (x.scale t + (Bag.returned w z).scale u) + C*t.val)
        ≤ (warm w).profile p y - (warm w).profile p z := by
  obtain ⟨C,hC⟩ := Air.pay_bound x .base
  refine ⟨C,fun w t u e z => ?_⟩
  have hv := Valid.place w u.pos
  obtain ⟨p,hp⟩ := M.diff hv (x.scale t + y.scale u) (x.scale t + z.scale u)
  have eu : 1 = u.val / u.val := by cash [u.pos]
  rw [map_add,map_add,add_sub_add_left_eq_sub,Air.zoom_eq _ hv p u eu,
    Air.zoom_eq _ hv p u eu] at hp
  refine ⟨_, (sub_le_sub le_rfl ?_).trans hp⟩
  apply (M.upper u.pos _ w).trans
  have hz : compRate w 1 = compRate w u.val / u.val := by
    cases w; exact eu; simp [compRate]
  let d := compRate w u.val / t.val
  rw [Bag.pay_add,Bag.scale_pay x t (rfl : d = _),Bag.scale_pay z u hz]
  let z' := (z.returned w).scale u
  obtain ⟨q,hq⟩ := M.diff .base ((x.pay d).scale t + z') (x.scale t + z')

  have et : 0 = 0 / t.val := by cash
  rw [map_add,map_add,add_sub_add_right_eq_sub,Air.zoom_eq _ .base q t et,
    Air.zoom_eq _ .base q t et] at hq
  refine sub_le_iff_le_add'.mp (hq.trans (sub_le_iff_le_add'.mpr (hC _ d _ t.pos.le ?_)))
  dsimp [d]
  cases w <;> simp only [compRate,id] <;> cash [t.pos]


lemma germ_warm (s : Finset (FinPlace K)) (z : Place K → Bag S K) {b : ℝ}
    (h : ∀ p : Sky S K, ∑ w ∈ spots s, (report p w y - report p w (z w)) ≤ b) :
    ∑ w ∈ spots s, (M.germ (x+y) - M.germ (x + (z w).returned w)) ≤ b := by
  obtain ⟨C,hC⟩ := M.warm_compare x y
  have d : Tendsto (fun t : Factor => (t.prod t).val) atBot (𝓝 0) := by
    simpa using! drip.mul drip
  have l (w) := (M.mixed x y drip d).sub
    ((M.mixed x ((z w).returned w) drip d).add (drip.const_mul C))
  simp only [mul_zero,add_zero] at l
  refine le_of_tendsto' (tendsto_finsetSum (spots s) (fun w _ => l w)) ?_
  intro t
  choose p hp using fun w => hC w t (t.prod t) rfl (z w)
  refine le_trans ?_ ((Finset.sum_le_sum (fun w _ => hp w)).trans (h p))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  exact sub_le_sub (M.product (t.prod t).pos _ s) le_rfl

end Atlas
end OAI.NumberTheory.RankCircuits.PF
