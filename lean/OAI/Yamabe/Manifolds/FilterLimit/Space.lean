module

public import OAI.Yamabe.Manifolds.Space.Smoothness

namespace OAI

/-!
# A parameter space for convergence along a filter

`FilterLimit l` adjoins a point to the discrete index set. The indices converge
to `limitPoint` along `l`. This construction need not be Hausdorff or locally
compact. Giving the limiting function as the value at the added point expresses
smooth convergence as regularity of a single parameterized family.
-/

@[expose] public section

open Filter Set Topology

namespace Yamabe.Manifolds

variable {I : Type*}

inductive FilterLimit.Base (l : Filter I)
  | limitPoint
  | at (i : I)

/-- The parameter space consisting of a discrete set with a point adjoined at which
a given filter converges. -/
abbrev FilterLimit (l : Filter I) := Param (FilterLimit.Base l)

namespace FilterLimit

variable {l : Filter I}

/-- The limit point. -/
@[match_pattern] abbrev limitPoint : FilterLimit l := Base.limitPoint

/-- A discrete point. -/
@[match_pattern] abbrev «at» (i : I) : FilterLimit l := Base.at i

instance : Inhabited (FilterLimit l) := ⟨.limitPoint⟩

variable {X Y : Type*}

/-- Extend a family on `I` across the missing point with a specified value. -/
def extend (f : I → X) (x₀ : X) (p : FilterLimit l) : X :=
  match p with
  | .limitPoint => x₀
  | .at i => f i

@[simp] theorem extend_limitPoint (f : I → X) (x₀ : X) :
    extend f x₀ (.limitPoint : FilterLimit l) = x₀ := rfl

@[simp] theorem extend_at (f : I → X) (x₀ : X) (i : I) :
    extend f x₀ (.at i : FilterLimit l) = f i := rfl

/-- Uncurried version of `extend` for parametrized families. -/
def extend₂ (f : I → X → Y) (f₀ : X → Y) (z : FilterLimit l × X) : Y :=
  extend f f₀ z.1 z.2

@[simp] theorem extend₂_limitPoint (f : I → X → Y) (f₀ : X → Y) (x : X) :
    extend₂ f f₀ ((.limitPoint : FilterLimit l), x) = f₀ x := rfl

@[simp] theorem extend₂_at (f : I → X → Y) (f₀ : X → Y) (i : I) (x : X) :
    extend₂ f f₀ ((.at i : FilterLimit l), x) = f i x := rfl

@[simp] theorem at_inj (i j : I) : (.at i : FilterLimit l) = .at j ↔ i = j :=
  ⟨fun h => Base.at.inj h, fun e => congrArg _ e⟩

theorem at_injective : Function.Injective (FilterLimit.at : I → FilterLimit l) :=
  fun _ _ => (at_inj _ _).mp

theorem limitPoint_ne_at (i : I) : (.limitPoint : FilterLimit l) ≠ .at i := by simp

theorem at_ne_limitPoint (i : I) : (.at i : FilterLimit l) ≠ .limitPoint := by simp

/-! ### Topology -/

noncomputable section

open Classical in
instance : TopologicalSpace (Base l) :=
  TopologicalSpace.mkOfNhds
    (Function.update pure .limitPoint (pure .limitPoint ⊔ l.map .at))

/-- `𝓝 .limitPoint` contains precisely the sets containing the missing point and
containing the discrete points eventually. -/
theorem nhds_limitPoint :
    𝓝 (.limitPoint : FilterLimit l) = pure .limitPoint ⊔ l.map .at := by
  classical
  have h : (pure .limitPoint : Filter (Base l)) ≤ pure .limitPoint ⊔ l.map .at := le_sup_left
  have := TopologicalSpace.nhds_mkOfNhds_single h .limitPoint
  rw [Function.update_self] at this
  exact this

theorem nhds_at (i : I) : 𝓝 (.at i : FilterLimit l) = pure (.at i) := by
  classical
  have h : (pure .limitPoint : Filter (Base l)) ≤ pure .limitPoint ⊔ l.map .at := le_sup_left
  have := TopologicalSpace.nhds_mkOfNhds_single h (.at i)
  rw [Function.update_of_ne (by simp)] at this
  exact this

theorem tendsto_at : Tendsto FilterLimit.at l (𝓝 (.limitPoint : FilterLimit l)) := by
  rw [nhds_limitPoint]
  exact le_sup_right

theorem eventually_limitPoint {P : FilterLimit l → Prop} :
    (∀ᶠ p in 𝓝 .limitPoint, P p) ↔ P .limitPoint ∧ ∀ᶠ i in l, P (.at i) := by
  rw [nhds_limitPoint]
  rfl

theorem mem_nhds_limitPoint {s : Set (FilterLimit l)} :
    s ∈ 𝓝 .limitPoint ↔ .limitPoint ∈ s ∧ FilterLimit.at ⁻¹' s ∈ l :=
  eventually_limitPoint (P := (· ∈ s))

theorem tendsto_limitPoint {f : FilterLimit l → X} {g : Filter X} :
    Tendsto f (𝓝 .limitPoint) g ↔ pure (f .limitPoint) ≤ g ∧ Tendsto (fun i => f (.at i)) l g := by
  rw [nhds_limitPoint, tendsto_sup, tendsto_map'_iff, Tendsto, map_pure]
  rfl

/-- Open iff eventually contains the discrete points in case it contains the missing one. -/
theorem isOpen_iff {s : Set (FilterLimit l)} :
    IsOpen s ↔ (.limitPoint ∈ s → FilterLimit.at ⁻¹' s ∈ l) := by
  constructor
  · exact fun h hm => tendsto_at (h.mem_nhds hm)
  · intro h
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    rcases p with _ | ⟨i⟩
    · exact mem_nhds_limitPoint.mpr ⟨hp, h hp⟩
    · rwa [nhds_at]

theorem isOpen_at (i : I) : IsOpen ({.at i} : Set (FilterLimit l)) :=
  isOpen_iff.mpr fun h => (limitPoint_ne_at i h).elim

theorem isClopen_mem_nhds_limitPoint {s : Set (FilterLimit l)} (h : s ∈ 𝓝 .limitPoint) :
    IsClopen s where
  left := isOpen_compl_iff.mp <| isOpen_iff.mpr fun hm => (hm (mem_of_mem_nhds h)).elim
  right := isOpen_iff.mpr fun _ => (mem_nhds_limitPoint.mp h).2

variable [TopologicalSpace X]

theorem continuousAt_limitPoint {f : FilterLimit l → X} :
    ContinuousAt f .limitPoint ↔ Tendsto (fun i => f (.at i)) l (𝓝 (f .limitPoint)) :=
  tendsto_limitPoint.trans (and_iff_right (pure_le_nhds _))

theorem continuousAt_at {f : FilterLimit l → X} (i : I) :
    ContinuousAt f (.at i) := by
  rw [ContinuousAt, nhds_at]
  exact tendsto_pure_nhds _ _

theorem continuous_iff {f : FilterLimit l → X} :
    Continuous f ↔ Tendsto (fun i => f (.at i)) l (𝓝 (f .limitPoint)) := by
  constructor
  · exact fun h => continuousAt_limitPoint.mp h.continuousAt
  · intro h
    apply continuous_iff_continuousAt.mpr
    rintro (_ | ⟨i⟩)
    · exact continuousAt_limitPoint.mpr h
    · exact continuousAt_at _

theorem continuous_extend {f : I → X} {x : X} :
    Continuous (extend (l := l) f x) ↔ Tendsto f l (𝓝 x) :=
  continuous_iff

/-! ### Products -/

omit [TopologicalSpace X] in
theorem nhds_limitPoint_prod_filter (f : Filter X) :
    𝓝 (.limitPoint : FilterLimit l) ×ˢ f =
      f.map (Prod.mk .limitPoint) ⊔ (l ×ˢ f).map (fun z => (.at z.1, z.2)) := by
  rw [nhds_limitPoint, sup_prod, pure_prod, prod_map_left]
  rfl

theorem eventually_limitPoint_prod {P : FilterLimit l × X → Prop} {x : X} :
    (∀ᶠ z in 𝓝 (.limitPoint, x), P z) ↔
      (∀ᶠ y in 𝓝 x, P (.limitPoint, y)) ∧ (∀ᶠ z in l ×ˢ 𝓝 x, P (.at z.1, z.2)) := by
  rw [nhds_prod_eq, nhds_limitPoint_prod_filter]
  rfl

theorem eventually_at_prod {P : FilterLimit l × X → Prop} {x : X} {i : I} :
    (∀ᶠ z in 𝓝 (.at i, x), P z) ↔ (∀ᶠ y in 𝓝 x, P (.at i, y)) := by
  rw [nhds_prod_eq, nhds_at, pure_prod]
  rfl

variable [TopologicalSpace Y]

theorem continuousAt_limitPoint_prod {f : FilterLimit l × X → Y} {x : X} :
    ContinuousAt f (.limitPoint, x) ↔
      ContinuousAt (fun y => f (.limitPoint, y)) x ∧
      Tendsto (fun z => f (.at z.1, z.2)) (l ×ˢ 𝓝 x) (𝓝 (f (.limitPoint, x))) := by
  rw [ContinuousAt, nhds_prod_eq, nhds_limitPoint_prod_filter,
    tendsto_sup, tendsto_map'_iff, tendsto_map'_iff]
  rfl

theorem continuousAt_at_prod {f : FilterLimit l × X → Y} {x : X} {i : I} :
    ContinuousAt f (.at i, x) ↔ ContinuousAt (fun y => f (.at i, y)) x := by
  rw [ContinuousAt, nhds_prod_eq, nhds_at, pure_prod, tendsto_map'_iff]
  rfl

theorem continuousWithinAt_limitPoint_prod {f : FilterLimit l × X → Y} {x : X} {s : Set X} :
    ContinuousWithinAt f (univ ×ˢ s) (.limitPoint, x) ↔
      ContinuousWithinAt (fun y => f (.limitPoint, y)) s x ∧
      Tendsto (fun z => f (.at z.1, z.2)) (l ×ˢ 𝓝[s] x) (𝓝 (f (.limitPoint, x))) := by
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ,
    nhds_limitPoint_prod_filter, tendsto_sup, tendsto_map'_iff, tendsto_map'_iff]
  rfl

theorem continuousWithinAt_at_prod {f : FilterLimit l × X → Y} {x : X} {i : I} {s : Set X} :
    ContinuousWithinAt f (univ ×ˢ s) (.at i, x) ↔
      ContinuousWithinAt (fun y => f (.at i, y)) s x := by
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ, nhds_at, pure_prod,
    tendsto_map'_iff]
  rfl

/-! ### Compactness -/

/-- Tube lemma in convenient form for eventually-quantified families. Parameter space
arbitrary to allow general parameter spaces. -/
theorem exists_eventually_forall_of_isCompact
    {K : Set X} {p : Y} {P : Y × X → Prop}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (p, x), P z) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ q in 𝓝 p, ∀ x ∈ U, P (q, x) := by
  simp only [nhds_prod_eq] at h
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_prod_iff.mp <| hK.mem_prod_nhdsSet_of_forall h
  refine ⟨interior U, isOpen_interior, subset_interior_iff_mem_nhdsSet.mpr hU, ?_⟩
  filter_upwards [hV] with q hq
  exact fun x hx => hVU ⟨hq, interior_subset hx⟩

theorem eventually_forall_of_isCompact
    {K : Set X} {P : FilterLimit l × X → Prop}
    (hK : IsCompact K) (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (.limitPoint, x), P z) :
    ∀ᶠ i in l, ∀ x ∈ K, P (.at i, x) := by
  exact tendsto_at.eventually <|
    hK.eventually_forall_of_forall_eventually (P := fun p x => P (p, x)) h

end
end FilterLimit
end Yamabe.Manifolds

end

end OAI
