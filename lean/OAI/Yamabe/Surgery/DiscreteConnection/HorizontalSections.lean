module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UnitInterval

namespace OAI

/-!
# Discrete connections and their horizontal sections

`Flat A s` encodes a local system of G-torsors on `s`, via near-diagonal
transport `A` (only matters fixed x and y very near x). No topology on G!
-/

@[expose] public section

open Set Filter
open scoped Topology unitInterval

namespace Yamabe.Surgery.DiscreteConnection

variable {X Y G : Type}

def pull (A : X → X → G) (f : Y → X) : Y → Y → G := fun x y => A (f x) (f y)

variable [TopologicalSpace X] [TopologicalSpace Y] [Group G]

def Horizontal (A : X → X → G) (s : Set X) (p : X → G) : Prop :=
  ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, p x * A x y = p y

def Flat (A : X → X → G) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, ∃ p, Horizontal A t p

variable {A : X → X → G} {s t : Set X} {p q : X → G} {x : X}
  {f : Y → X} {u : Set Y}

theorem Horizontal.mono (h : Horizontal A s p) (hs : t ⊆ s) : Horizontal A t p :=
  fun x hx => (h x (hs hx)).filter_mono (nhdsWithin_mono _ hs)

theorem Horizontal.pull (h : Horizontal A s p) (hf : ContinuousOn f u)
    (hf' : MapsTo f u s) : Horizontal (pull A f) u (p ∘ f) :=
  fun y hy => ((hf y hy).tendsto_nhdsWithin hf').eventually (h _ (hf' hy))

theorem Flat.mono (h : Flat A s) (hs : t ⊆ s) : Flat A t := by
  intro x hx
  obtain ⟨v, hv, hh⟩ := h x (hs hx)
  exact ⟨v, nhdsWithin_mono _ hs hv, hh⟩

theorem Flat.pull (h : Flat A s) (hf : ContinuousOn f u)
    (hf' : MapsTo f u s) : Flat (pull A f) u := by
  intro y hy
  obtain ⟨t, ht, p, hp⟩ := h _ (hf' hy)
  exact ⟨u ∩ f ⁻¹' t,
    inter_mem self_mem_nhdsWithin ((hf y hy).tendsto_nhdsWithin hf' ht),
    _, hp.pull (hf.mono inter_subset_left) fun _ hx => hx.2⟩

theorem Horizontal.congr (h : Horizontal A s p) (hq : EqOn q p s) : Horizontal A s q := by
  intro x hx
  filter_upwards [h x hx, self_mem_nhdsWithin] with y he hy
  rw [hq hx, hq hy, he]

theorem Horizontal.const_mul (h : Horizontal A s p) (g : G) :
    Horizontal A s (fun x => g * p x) :=
  fun x hx => (h x hx).mono fun _ he => by rw [mul_assoc, he]

theorem Horizontal.normalize (h : Horizontal A s p) (x : X) (g : G) :
    ∃ q, Horizontal A s q ∧ q x = g :=
  ⟨_, h.const_mul (g / p x), div_mul_cancel _ _⟩

theorem Flat.diag (h : Flat A s) (hx : x ∈ s) : A x x = 1 := by
  obtain ⟨t, ht, p, hp⟩ := h x hx
  have xt := mem_of_mem_nhdsWithin hx ht
  exact mul_left_cancel (((hp x xt).self_of_nhdsWithin xt).trans (mul_one _).symm)

theorem Horizontal.div_eq (h : Horizontal A s p) (hq : Horizontal A s q)
    (hs : IsPreconnected s) {y : X} (hx : x ∈ s) (hy : y ∈ s) :
    p x / q x = p y / q y := by
  have hc : IsLocallyConstant (fun a : s => p a / q a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
    have ht : Tendsto Subtype.val (𝓝 a) (𝓝[s] a.val) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        continuous_subtype_val.continuousAt (Eventually.of_forall Subtype.property)
    filter_upwards [ht.eventually (h _ a.property), ht.eventually (hq _ a.property)] with b hp hq
    rw [← hp, ← hq, mul_div_mul_right_eq_div]
  have := isPreconnected_iff_preconnectedSpace.mp hs
  exact hc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

theorem Horizontal.eqOn (h : Horizontal A s p) (hq : Horizontal A s q)
    (hs : IsPreconnected s) (hx : x ∈ s) (hEq : p x = q x) : EqOn p q s := by
  intro y hy
  apply div_eq_one.mp
  rw [h.div_eq hq hs hy hx, hEq, div_self']

private theorem hor_at_closed (h : Horizontal A s p) (hs : IsClosed s) (x : X) :
    ∀ᶠ y in 𝓝[s] x, p x * A x y = p y := by
  by_cases hx : x ∈ s
  · exact h x hx
  have hn : sᶜ ∈ 𝓝[s] x := mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds hx)
  filter_upwards [hn, self_mem_nhdsWithin] with _ hn hy using (hn hy).elim

theorem Horizontal.union_closed (h : Horizontal A s p) (h' : Horizontal A t p)
    (hs : IsClosed s) (ht : IsClosed t) : Horizontal A (s ∪ t) p := by
  intro x _
  rw [nhdsWithin_union, eventually_sup]
  exact ⟨hor_at_closed h hs x, hor_at_closed h' ht x⟩

theorem Horizontal.piecewise_closed [∀ x, Decidable (x ∈ s)]
    (h : Horizontal A s p) (hq : Horizontal A t q) (hs : IsClosed s) (ht : IsClosed t)
    (he : EqOn p q (s ∩ t)) : Horizontal A (s ∪ t) (s.piecewise p q) := by
  refine Horizontal.union_closed (h.congr fun _ hx => piecewise_eq_of_mem _ _ _ hx)
    (hq.congr ?_) hs ht
  intro x hx
  by_cases xs : x ∈ s
  · rw [piecewise_eq_of_mem _ _ _ xs]
    exact he ⟨xs,hx⟩
  · exact piecewise_eq_of_notMem _ _ _ xs

theorem Flat.interval {A : I → I → G} (h : Flat A univ) : ∃ p, Horizontal A univ p := by
  classical
  choose t ht p hp using fun i : I => h i trivial
  simp only [nhdsWithin_univ] at ht
  obtain ⟨a, a0, am, ⟨n, hn⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => interior (t i))
      (fun _ => isOpen_interior) (fun i _ => mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (ht i)⟩)
  have step (k : ℕ) : ∃ p, Horizontal A (Iic (a k)) p := by
    induction k with
    | zero =>
      rw [a0]
      refine ⟨_, (hp 0).mono fun i hi => ?_⟩
      have : i = 0 := le_antisymm hi i.2.1
      rw [this]; exact mem_of_mem_nhds (ht 0)
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨i, hi⟩ := sub k
      obtain ⟨r, hr, he⟩ := ((hp i).mono (hi.trans interior_subset)).normalize (a k) (q (a k))
      rw [← Iic_union_Icc_eq_Iic (am k.le_succ)]
      refine ⟨_, hq.piecewise_closed hr isClosed_Iic isClosed_Icc (fun j hj => ?_)⟩
      rw [show j = a k from le_antisymm hj.1 hj.2.1, he]
  obtain ⟨q,hq⟩ := step n
  rw [hn n le_rfl] at hq
  exact ⟨_, hq.mono fun i _ => i.2.2⟩

/- For a family of vertical sections, horizontality at a fixed basepoint
in a time-slice propagates to all times. In a local trivialization, vertical
sections are constant on short intervals. -/
private theorem propagate {B : (I × X) → (I × X) → G} (h : Flat B (univ ×ˢ s))
    (P : X → I → G)
    (hP : ∀ y ∈ s, Horizontal (pull B (fun i => (i,y))) univ (P y))
    (hx : x ∈ s) :
    IsLocallyConstant (fun i => ∀ᶠ y in 𝓝[s] x, P x i * B (i,x) (i,y) = P y i) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun i => ?_
  obtain ⟨t, ht, Q, hQ⟩ := h (i,x) ⟨trivial, hx⟩
  obtain ⟨u, hu, v, hv, sub⟩ := mem_nhdsWithin_prod_iff.mp ht
  rw [nhdsWithin_univ] at hu
  obtain ⟨a,b,hi,hn,ha⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  have xv := mem_of_mem_nhdsWithin hx hv
  have move (k l : I) (hk : k ∈ Icc a b) (hl : l ∈ Icc a b)
      (y : X) (hy : y ∈ s) (yv : y ∈ v) :
      P y k / Q (k,y) = P y l / Q (l,y) :=
    ((hP y hy).mono (subset_univ _)).div_eq
      (hQ.pull (continuous_id.prodMk continuous_const).continuousOn
        fun _ hj => sub ⟨ha hj,yv⟩)
      isPreconnected_Icc hk hl
  have near (k : I) (hk : k ∈ Icc a b) :
      ∀ᶠ y in 𝓝[s] x, Q (k,x) * B (k,x) (k,y) = Q (k,y) :=
    (hQ.pull (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => sub ⟨ha hk, hy⟩) x xv).filter_mono (nhdsWithin_le_of_mem hv)
  have eq (k : I) (hk : k ∈ Icc a b) :
      (∀ᶠ y in 𝓝[s] x, P x k * B (k,x) (k,y) = P y k) ↔
        ∀ᶠ y in 𝓝[s] x, P x i / Q (i,x) = P y i / Q (i,y) := by
    apply eventually_congr
    filter_upwards [near k hk, self_mem_nhdsWithin, hv] with y he hy yv
    rw [move _ _ hi hk _ hx xv, move _ _ hi hk _ hy yv, ← he,
      ← mul_div_mul_right_eq_div (P x k) _ (B (k,x) (k,y))]
    exact div_left_inj.symm
  filter_upwards [hn] with j hj using propext ((eq j hj).trans (eq i hi).symm)

theorem Flat.slice {B : (I × X) → (I × X) → G} (h : Flat B (univ ×ˢ s))
    {a : I} (hp : Horizontal (DiscreteConnection.pull B (fun x => (a,x))) s p) (b : I) :
    ∃ q, Horizontal (DiscreteConnection.pull B (fun x => (b,x))) s q := by
  have lift (y : X) (hy : y ∈ s) :
      ∃ q, Horizontal (DiscreteConnection.pull B (fun i => (i,y))) univ q ∧ q a = p y := by
    have hy' : MapsTo (fun i : I => (i,y)) univ (univ ×ˢ s) := fun _ _ => ⟨trivial, hy⟩
    obtain ⟨q,hq⟩ := (h.pull (continuous_id.prodMk continuous_const).continuousOn hy').interval
    exact hq.normalize a (p y)
  choose! P hP hPa using lift
  refine ⟨fun y => P y b, fun x hx => ?_⟩
  apply ((propagate h P hP hx).apply_eq_of_preconnectedSpace a b).mp
  filter_upwards [hp x hx, self_mem_nhdsWithin] with y he hy
  rw [hPa x hx, hPa y hy]
  exact he

theorem Flat.contract (h : Flat A s) (f : I × X → X) (x₀ : X)
    (hf : ContinuousOn f (univ ×ˢ s)) (hf' : MapsTo f (univ ×ˢ s) s)
    (hf0 : ∀ x ∈ s, f (0,x) = x) (hf1 : ∀ x ∈ s, f (1,x) = x₀) :
    ∃ p, Horizontal A s p := by
  have h1 : Horizontal (DiscreteConnection.pull (DiscreteConnection.pull A f) (fun x => (1,x))) s (fun _ => 1) := by
    intro x hx
    have h0 : x₀ ∈ s := hf1 x hx ▸ hf' (show (1,x) ∈ _ from ⟨trivial, hx⟩)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [DiscreteConnection.pull, DiscreteConnection.pull, hf1 x hx, hf1 y hy, h.diag h0, mul_one]
  obtain ⟨p,hp⟩ := (h.pull hf hf').slice h1 0
  refine ⟨p, fun x hx => ?_⟩
  filter_upwards [hp x hx, self_mem_nhdsWithin] with y he hy
  rwa [DiscreteConnection.pull, DiscreteConnection.pull, hf0 x hx, hf0 y hy] at he

variable [AddCommMonoid X] [ContinuousAdd X] [Module ℝ X] [ContinuousSMul ℝ X]

theorem Flat.starConvex (h : Flat A s) (hs : StarConvex ℝ x s) :
    ∃ p, Horizontal A s p := by
  apply h.contract (fun z => (z.1 : ℝ) • x + (1 - (z.1 : ℝ)) • z.2) x
  · have h₁ : Continuous (fun z : I × X => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((h₁.smul continuous_const).add ((continuous_const.sub h₁).smul continuous_snd)).continuousOn
  · exact fun z hz => hs hz.2 z.1.2.1 (sub_nonneg.mpr z.1.2.2) (add_sub_cancel _ _)
  · intro y _; simp
  · intro y _; simp

theorem Flat.convex (h : Flat A s) (hs : Convex ℝ s) :
    ∃ p, Horizontal A s p := by
  rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨fun _ => 1, fun _ h => h.elim⟩
  exact h.starConvex (hs hx)

end Yamabe.Surgery.DiscreteConnection

end

end OAI
