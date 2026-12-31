module

public import OAI.NumberTheory.Langlands.Tensor.Price.Topology
public import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-! # Closedness and compactness -/

noncomputable section

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor

theorem coe_unbotD {a : WithBot ℝ} (h : a ≠ ⊥) (d) : ↑(a.unbotD d) = a := by
  cases a
  · contradiction
  · rfl

theorem continuousAt_unbotD (d : ℝ) {a : WithBot ℝ} (h : a ≠ ⊥) :
    ContinuousAt (WithBot.unbotD d) a := by
  rw [ContinuousAt, WithBot.isEmbedding_coe.tendsto_nhds_iff, coe_unbotD h]
  apply tendsto_id.congr'
  filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds h]
    with x hx
  exact (coe_unbotD hx d).symm

/-- Convenient way of proving closedness by taking limits in a filter. -/
theorem closed_limits {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    (h : ∀ ⦃l : Filter Z⦄ [l.NeBot] ⦃z⦄, Tendsto (fun a => a) l (𝓝 z) →
      (∀ᶠ a in l, a ∈ s) → z ∈ s) : IsClosed s := by
  rw [isClosed_iff_clusterPt]
  intro z hz
  let : (𝓝[s] z).NeBot := hz
  exact h (l := 𝓝[s] z) (tendsto_id.mono_left nhdsWithin_le_nhds)
    self_mem_nhdsWithin

namespace Price

variable {X K : Type} [Field K] {τ : Tariff K}

section

variable {ι : Type*} {l : Filter ι} {P : ι → Price X K} {p : Price X K}

theorem tendsto_iff : Tendsto P l (𝓝 p) ↔
    ∀ ⦃α⦄ [Finite α] (A : Format X α) (t : α → K),
      Tendsto (fun i => (P i).eval A t) l (𝓝 (p.eval A t)) :=
  tendsto_pi_nhds.trans
    ⟨fun h _ _ _ _ => h _, fun h => Test.ind (fun A t => h A t)⟩

theorem tendsto_eval (hp : Tendsto P l (𝓝 p))
    {α} [Finite α] (A : Format X α) (t : α → K) :
    Tendsto (fun i => (P i).eval A t) l (𝓝 (p.eval A t)) :=
  tendsto_iff.mp hp A t

private theorem tendsto_width_core (hp : Tendsto P l (𝓝 p))
    (hne : ∀ {α} [Finite α] {A : Format X α} {t}, p.eval A t = ⊥ ↔ t = 0)
    (τ : Tariff K) (s : Finset X) :
    Tendsto (fun i => (P i).width τ s) l (𝓝 (p.width τ s)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp; exact tendsto_const_nhds
  simp only [width, dite_eq_left hs]
  have ne : p.eval (.diag s hs) (fun _ : Bool => 1) ≠ ⊥ :=
    hne.not.mpr (Function.ne_iff.mpr ⟨false,one_ne_zero⟩)
  exact (((continuousAt_unbotD 0 ne).tendsto.comp
    (tendsto_eval hp _ _)).div_const _).sub tendsto_const_nhds

theorem tendsto_width (hp : Tendsto P l (𝓝 p)) (h : p.WeakLaw τ) (s : Finset X) :
    Tendsto (fun i => (P i).width τ s) l (𝓝 (p.width τ s)) :=
  tendsto_width_core hp h.bot_iff τ s

theorem tendsto_gap (hp : Tendsto P l (𝓝 p)) (h : p.WeakLaw τ) (x y : X) :
    Tendsto (fun i => (P i).gap τ x y) l (𝓝 (p.gap τ x y)) :=
  tendsto_width hp h _

variable [l.NeBot]

theorem CostLE.limit {α β} [Finite α] [Finite β] {A : Format X α} {B : Format X β}
    {M} {c : ι → WithBot ℝ} {d} (hp : Tendsto P l (𝓝 p)) (hc : Tendsto c l (𝓝 d))
    (h : ∀ᶠ i in l, (P i).CostLE A B M (c i)) :
    p.CostLE A B M d :=
  fun _ _ C t => le_of_tendsto_of_tendsto
    (tendsto_eval hp _ _) ((tendsto_eval hp _ _).add hc)
    (h.mono fun _ k => k C t)

theorem MatrixLaw.limit (hp : Tendsto P l (𝓝 p))
    (h : ∀ᶠ i in l, (P i).MatrixLaw τ) : p.MatrixLaw τ := by
  constructor
  intro _ _ _ _ x M
  exact CostLE.limit hp tendsto_const_nhds (h.mono fun _ k => k.matrix x M)

theorem WeakLaw.limit (hp : Tendsto P l (𝓝 p))
    (h : ∀ᶠ i in l, (P i).WeakLaw τ) : p.WeakLaw τ := by
  have bot {α} [Finite α] {A : Format X α} {t} : p.eval A t = ⊥ ↔ t = 0 := by
    constructor
    · intro hz
      funext a
      have low : τ.charge (t a) ≤ p.eval A t :=
        le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_eval hp A t)
          (h.mono fun _ k => k.entry_le A t a)
      exact τ.charge_eq_bot.mp (le_bot_iff.mp (low.trans_eq hz))
    · intro hz
      exact tendsto_nhds_unique_of_eventuallyEq (tendsto_eval hp A t) tendsto_const_nhds
        (h.mono fun _ k => k.bot_iff.mpr hz)
  have w := tendsto_width_core hp bot τ
  refine ⟨MatrixLaw.limit hp (h.mono fun _ k => k.toMatrixLaw), bot, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β _ _ A B t u
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_eval hp _ _)
      ((tendsto_eval hp A t).add (tendsto_eval hp B u))
      (h.mono fun _ k => k.prod A B t u)
  · exact fun x => tendsto_nhds_unique_of_eventuallyEq (tendsto_eval hp _ _)
      tendsto_const_nhds (h.mono fun _ k => k.scalar x)
  · intro _ _ x t
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_eval hp _ _)
      tendsto_const_nhds (h.mono fun _ k => k.single x t)
  · intro _ _ _ _ s hs A hA t
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_eval hp _ _)
      (tendsto_soft ((w s).add tendsto_const_nhds)
        (g := fun j i => (P j).eval (A i) (t i)) (fun _ => tendsto_eval hp _ _))
      (h.mono fun _ k => k.direct s hs A hA t)
  · intro _ _ _ _ s hs A hA t
    exact le_of_tendsto_of_tendsto (tendsto_eval hp _ _)
      (tendsto_soft ((w s).add tendsto_const_nhds)
        (g := fun j i => (P j).eval A (t i)) (fun _ => tendsto_eval hp _ _))
      (h.mono fun _ k => k.sum_le s hs hA t)

theorem Law.limit (hp : Tendsto P l (𝓝 p))
    (h : ∀ᶠ i in l, (P i).Law τ) : p.Law τ := by
  have weak := WeakLaw.limit hp (h.mono fun _ k => k.toWeakLaw)
  refine ⟨weak, ?_, ?_⟩
  · exact fun s => le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_width hp weak s) (h.mono fun _ k => k.width_nonneg s)
  intro _ _ _ _ x y B t
  exact le_of_tendsto_of_tendsto (tendsto_eval hp _ _)
    ((tendsto_eval hp _ _).add ((WithBot.continuous_coe.tendsto _).comp
      ((tendsto_gap hp weak x y).mul tendsto_const_nhds)))
    (h.mono fun _ k => k.move x y B t)

end

theorem isClosed_matrixLaw (X : Type) (τ : Tariff K) :
    IsClosed {p : Price X K | p.MatrixLaw τ} :=
  closed_limits (fun _ _ _ ht h => MatrixLaw.limit ht h)

theorem isClosed_weakLaw (X : Type) (τ : Tariff K) :
    IsClosed {p : Price X K | p.WeakLaw τ} :=
  closed_limits (fun _ _ _ ht h => WeakLaw.limit ht h)

theorem isClosed_law (X : Type) (τ : Tariff K) :
    IsClosed {p : Price X K | p.Law τ} :=
  closed_limits (fun _ _ _ ht h => Law.limit ht h)

/-- Pointwise upper bounded closed sets are compact. -/
theorem compact_of_bounded {s : Set (Price X K)} (hs : IsClosed s)
    (h : ∀ t : Test X K, ∃ a, ∀ p ∈ s, p t ≤ a) : IsCompact s := by
  choose u hu using h
  have : IsCompact {p : Price X K | ∀ t, p t ∈ Set.Icc ⊥ (u t)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  exact this.of_isClosed_subset hs (fun p hp t => ⟨bot_le,hu t p hp⟩)

set_option backward.isDefEq.respectTransparency.types false in
theorem WeakLaw.width_union_bound [DecidableEq X] {p : Price X K} (hp : p.WeakLaw τ)
    {s t} {x : X} (hs : x ∈ s) (ht : x ∈ t) :
    p.width τ (s ∪ t) ≤ p.width τ s + p.width τ t + τ.side := by
  let A : Format X Bool := .diag s ⟨x,hs⟩
  let B : Format X Bool := .diag t ⟨x,ht⟩
  let f : Bool ↪ Bool × Bool := ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩
  have hb : (A.prod B).IsBox (Set.range f) := by
    intro i hi
    obtain ⟨_,⟨j,rfl⟩,e,k⟩ := hi x
    exact ⟨j,Prod.ext (e hs).symm (k ht).symm⟩
  have hu : (s ∪ t).Nonempty := ⟨x,Finset.mem_union_left _ hs⟩
  have e : (A.prod B).pull f = .diag _ hu := by
    ext
    simp [A,B,f,or_imp]
  have h := hp.box_pull f hb (fun i => (fun _ => (1:K)) i.1 * (fun _ => 1) i.2)
  rw [hp.prod A B (fun _ => 1) (fun _ => 1), e] at h
  simp only [Function.comp_def, one_mul,A,B,hp.diag_bit] at h
  rw [← WithBot.coe_add,WithBot.coe_le_coe,← add_mul,
    mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))] at h
  linarith

theorem compact_weakLaw {z : Set (Price X K)} (τ : Tariff K) (hz : IsClosed z)
    (weak : ∀ p ∈ z, p.WeakLaw τ)
    (gap : ∀ x y, ∃ a, ∀ p ∈ z, p.gap τ x y ≤ a) :
    IsCompact z := by
  classical
  have bd (s : Finset X) : ∃ a, ∀ p ∈ z, p.width τ s ≤ a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert y s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · exact ⟨0,fun p hp => ((weak p hp).width_singleton y).le⟩
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := gap y x
      refine ⟨b+a+τ.side,fun p hp => ?_⟩
      have h := (weak p hp).width_union_bound (show x ∈ ({y,x}:Finset X) from by simp) hx
      rw [← gap_def, Finset.insert_union, Finset.singleton_union,
        Finset.insert_eq_of_mem hx] at h
      exact h.trans (add_le_add_left (add_le_add (hb p hp) (ha p hp)) _)
  apply compact_of_bounded hz
  apply Test.ind
  intro α _ A t
  change ∃ a, ∀ p ∈ z, p.eval A t ≤ a
  rcases A.support.eq_empty_or_nonempty with h | h
  · have sub : Subsingleton α := ⟨fun _ _ =>
      A.sep (fun _ => A.on_support (by simp [h]) _ _)⟩
    cases isEmpty_or_nonempty α
    · exact ⟨⊥, fun p hp => ((weak p hp).bot_iff.mpr (Subsingleton.elim ..)).le⟩
    · let a := Classical.arbitrary α
      exact ⟨τ.charge (t a), fun p hp => ((weak p hp).spike A t a
        (fun _ hn => (hn (Subsingleton.elim ..)).elim)).le⟩
  obtain ⟨b,hb⟩ := bd A.support
  exact ⟨_,fun p hp => ((weak p hp).entries_upper h A.on_support t).trans
    (soft_parameter (add_le_add_left (hb p hp) _) _)⟩

theorem isCompact_weakLaw_gap_le (τ : Tariff K) (g : X → X → ℝ) :
    IsCompact {p : Price X K | p.WeakLaw τ ∧ ∀ x y, p.gap τ x y ≤ g x y} := by
  refine compact_weakLaw τ ?_ (fun _ h => h.1) (fun x y => ⟨_,fun _ h => h.2 x y⟩)
  apply closed_limits
  intro l _ p ht h
  have weak := WeakLaw.limit ht (h.mono fun _ k => k.1)
  exact ⟨weak, fun x y => le_of_tendsto_of_tendsto (tendsto_gap ht weak x y)
    tendsto_const_nhds (h.mono fun _ k => k.2 x y)⟩

theorem isCompact_law_gap_le (τ : Tariff K) (g : X → X → ℝ) :
    IsCompact {p : Price X K | p.Law τ ∧ ∀ x y, p.gap τ x y ≤ g x y} := by
  convert (isCompact_weakLaw_gap_le τ g).inter_left (isClosed_law X τ) using 1
  ext
  exact ⟨fun ⟨a,b⟩ => ⟨a,a.toWeakLaw,b⟩, fun ⟨a,_,b⟩ => ⟨a,b⟩⟩

@[fun_prop] theorem continuous_over {L : Type} [Field L] (f : L →+* K) :
    Continuous (fun p : Price X K => p.over f) :=
  continuous_iff.mpr (fun _ _ _ _ => by simp only [over_eval]; exact continuous_eval ..)

@[fun_prop] theorem continuous_along {Y} (f : Y → X) :
    Continuous (fun p : Price X K => p.along f) :=
  continuous_iff.mpr (fun _ _ _ _ => by simp only [along_eval]; exact continuous_eval ..)

theorem continuous_scale {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun p : Price X K => p.scale r) :=
  continuous_iff.mpr (fun _ _ A t => (continuous_const_mul_price hr).comp (continuous_eval A t))

end Price
end OAI.NumberTheory.Langlands.Tensor
