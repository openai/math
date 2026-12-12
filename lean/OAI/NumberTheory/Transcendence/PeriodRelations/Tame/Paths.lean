module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Basic
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology

/-!
# The path filter and semialgebraic step functions

`paths B` is a filter on curves testing continuity against all
semialgebraic real observables. E.g., if `x : B → C` is semialgebraic
with `C` a semialgebraic space, then `x ∘ p` is continuous for paths
`p`, eventually. If a function on `B` is constant along such paths,
then (for `B` a semialgebraic object) it's a *step function*:
takes finitely many values and all fibers are semialgebraic.

This file systematically works even without a topology on `B`.

Assembly input for some theorems: `[Geo.SATopology]`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame

open Filter Set Topology
open Geo
open scoped unitInterval

variable {B C : Type} [SACoord B] [SACoord C]

/-- Extract a single test observable in Euclidean space whose continuity along
a curve suffices for a given property. -/
lemma extract {P : (I → B) → Prop} (h : ∀ᶠ p in paths B, P p) :
    ∃ (ι : Type) (_ : Finite ι) (f : B → ι → ℝ), SA ∅ f ∧
      ∀ p, Continuous (fun t => f (p t)) → P p := by
  change {p | P p} ∈ paths B at h
  rw [paths, iInf_subtype'] at h
  obtain ⟨s, hs, V, hV, h⟩ := mem_iInf.mp h
  refine ⟨s, hs, fun b i => i.val.val b, SA.pi_iff.mpr (fun i => i.val.property), fun p hp => ?_⟩
  change p ∈ {p | P p}
  rw [h]
  exact mem_iInter.mpr fun i => mem_principal.mp (hV i) ((continuous_apply i).comp hp)

lemma const_path {P : (I → B) → Prop} (h : ∀ᶠ p in paths B, P p) (b : B) :
    P (fun _ => b) := by
  obtain ⟨_,_,_,_,h⟩ := extract h
  exact h _ continuous_const

lemma eventually_real {f : B → ℝ} (hf : SA ∅ f) :
    ∀ᶠ p in paths B, Continuous (fun t => f (p t)) :=
  mem_iInf_of_mem f (mem_iInf_of_mem hf (mem_principal_self _))

lemma tendsto {f : B → C} (hf : SA ∅ f) :
    Tendsto (fun p t => f (p t)) (paths B) (paths C) := by
  exact tendsto_iInf.mpr fun _ => tendsto_iInf.mpr fun hg =>
    tendsto_principal.mpr (eventually_real (hg.comp hf))

lemma eventually_continuous_comp {D : Type*} [SACoord D] [TopologicalSpace D]
    [SASpace ∅ D] {f : B → D} (hf : SA ∅ f) :
    ∀ᶠ p in paths B, Continuous (fun t => f (p t)) := by
  obtain ⟨n,g,hg,e⟩ := SASpace.exists_embedding ∅ D
  filter_upwards [eventually_all.mpr fun i => eventually_real ((SA.pi_iff.mp hg i).comp hf)]
    with p hp
  exact e.continuous_iff.mpr (continuous_pi hp)

lemma eventually_continuous (B : Type) [SACoord B] [TopologicalSpace B] [SASpace ∅ B] :
    ∀ᶠ p in paths B, Continuous p :=
  eventually_continuous_comp SA.self

lemma reparam {P : (I → B) → Prop} (h : ∀ᶠ p in paths B, P p) :
    ∀ᶠ p in paths B, ∀ u : I → I, Continuous u → P (fun t => p (u t)) := by
  obtain ⟨ι,_,f,hf,h⟩ := extract h
  filter_upwards [eventually_continuous_comp hf] with p hp u hu
  exact h _ (hp.comp hu)

variable {α β : Sort*} {f : B → α}

namespace Step

lemma all (h : Step f) : ∀ᶠ p in paths B, ∀ t u : I, f (p t) = f (p u) := by
  filter_upwards [reparam h] with p hp t u
  have H (t : I) : f (p 0) = f (p t) := by
    simpa using hp (fun s => s * t) (by fun_prop)
  exact (H t).symm.trans (H u)

lemma const (a : α) : Step (fun _ : B => a) :=
  Eventually.of_forall fun _ => rfl

lemma congr {g : B → α} (h : Step f) (e : ∀ b, f b = g b) : Step g :=
  (funext e : f = g) ▸ h

lemma comp {g : C → B} (h : Step f) (hg : SA ∅ g) :
    Step (fun c => f (g c)) :=
  (tendsto hg).eventually h

lemma map (h : Step f) (g : α → β) : Step (fun b => g (f b)) :=
  Eventually.mono h fun _ => congrArg g

lemma map₂ {γ : Sort*} {g : B → β} (hf : Step f) (hg : Step g)
    (u : α → β → γ) : Step (fun b => u (f b) (g b)) := by
  filter_upwards [hf,hg] with _ h k
  rw [h,k]

lemma pi {ι : Sort*} [Finite ι] {δ : ι → Sort*} {g : B → ∀ i, δ i}
    (h : ∀ i, Step (fun b => g b i)) : Step g :=
  (eventually_all.mpr h).mono fun _ => funext

lemma prodMk {α β : Type*} {f : B → α} {g : B → β} (hf : Step f) (hg : Step g) :
    Step (fun b => (f b, g b)) :=
  hf.map₂ hg Prod.mk

lemma of_imp {g : B → β} (h : Step g) (k : ∀ a b, g a = g b → f a = f b) :
    Step f :=
  Eventually.mono h fun _ => k _ _

end Step

lemma step_of_sa {P : B → Prop} (h : SA ∅ P) : Step P := by
  classical
  filter_upwards [eventually_real (h.ite SA.zero SA.one)] with p hp
  have H (t u : I) (ht : P (p t)) : P (p u) := by
    by_contra hu
    obtain ⟨x, hx⟩ := intermediate_value_univ t u hp
      (show (2 : ℝ)⁻¹ ∈ _ by simp only [ite_eq_left ht, ite_eq_right hu, mem_Icc]; norm_num)
    dsimp only at hx
    split at hx <;> norm_num at hx
  exact propext ⟨H _ _, H _ _⟩

/-- Membership in a fixed semialgebraic piece doesn't change, eventually. -/
lemma eventually_stay {s : Set B} (h : SA ∅ (fun b => b ∈ s)) :
    ∀ᶠ p in paths B, p 0 ∈ s → ∀ t, p t ∈ s :=
  (step_of_sa h).all.mono fun _ h a t => (h 0 t).mp a

/-- Localize to a semialgebraic subset. -/
lemma eventually_of_restrict {s : Set B} (hs : SA ∅ (fun b => b ∈ s))
    {P : (I → B) → Prop} (h : ∀ᶠ p in paths s, P (fun t => p t)) :
    ∀ᶠ p in paths B, p 0 ∈ s → P p := by
  classical
  obtain ⟨ι,_,f,hf,h⟩ := extract h
  let g (b : B) := if h : b ∈ s then f ⟨b,h⟩ else fun _ => 0
  have hg : SA ∅ g := hs.dite hf (SA.pi_iff.mpr fun _ => SA.zero)
  filter_upwards [eventually_continuous_comp hg, eventually_stay hs] with p hp k a
  exact h (fun t => ⟨p t, k a t⟩) (hp.congr fun t => dite_eq_left (k a t))

/-- Glue along a finite semialgebraic cover. -/
lemma glue {P : (I → B) → Prop} {ι : Sort*} [Finite ι] (s : ι → Set B)
    (hs : ∀ i, SA ∅ (fun b => b ∈ s i)) (cov : ∀ b, ∃ i, b ∈ s i)
    (h : ∀ i, ∀ᶠ p in paths (s i), P (fun t => p t)) :
    ∀ᶠ p in paths B, P p := by
  filter_upwards [eventually_all.mpr fun i => eventually_of_restrict (hs i) (h i)] with p hp
  obtain ⟨i, hi⟩ := cov (p 0)
  exact hp i hi

lemma Step.glue {ι : Sort*} [Finite ι] (s : ι → Set B)
    (hs : ∀ i, SA ∅ (fun b => b ∈ s i)) (cov : ∀ b, ∃ i, b ∈ s i)
    (h : ∀ i, Step (fun b : s i => f b)) :
    Step f :=
  Tame.glue (P := fun p => f (p 0) = f (p 1)) s hs cov h

lemma Step.of_finite {α : Type*} {f : B → α} (fin : (range f).Finite)
    (h : ∀ a ∈ range f, SA ∅ (fun b => f b = a)) : Step f :=
  letI := fin.fintype
  Step.glue (fun a : range f => {b | f b = a}) (fun a => h a a.property)
    (fun b => ⟨⟨_,mem_range_self b⟩,rfl⟩) fun a =>
      (Step.const a.val).congr fun b => b.property.symm

section

variable [SATopology] [SAObject ∅ B]

/-- A finite semialgebraic cover in which points can be connected by curves
satisfying a given eventual property. Ideal to show a step function has
finite range and semialgebraic fibers. -/
lemma cover_connect {P : (I → B) → Prop} (h : ∀ᶠ p in paths B, P p) :
    ∃ (n : ℕ) (s : Fin n → Set B),
      (∀ i, SA ∅ (fun b => b ∈ s i)) ∧
      (∀ b, ∃ i, b ∈ s i) ∧
      ∀ i x y, x ∈ s i → y ∈ s i → ∃ p : I → B,
        p 0 = x ∧ p 1 = y ∧ (∀ t, p t ∈ s i) ∧ P p := by
  obtain ⟨ι,_,g,hg,h⟩ := extract h
  have := SASpace.subtype hg.range
  let e := rangeFactorization g
  have he : SA ∅ e := SA.subtype_iff.mpr hg
  obtain ⟨n,U,hU⟩ := SATopology.exists_good_cover ∅ (range g)
  refine ⟨n, fun i => e ⁻¹' U i, fun i => (hU.sa i).comp he, fun b => hU.cover (e b),
    fun i x y hx hy => ?_⟩
  have := (hU.contractible i ⟨_,hx⟩).space
  let q := PathConnectedSpace.somePath (⟨e x, hx⟩ : U i) ⟨e y, hy⟩

  have lift (t : I) : ∃ b, e b = (q t).val ∧ (t = 0 → b = x) ∧ (t = 1 → b = y) := by
    by_cases h0 : t = 0
    · subst t
      exact ⟨x, by rw [q.source], fun _ => rfl, fun h => (zero_ne_one h).elim⟩
    by_cases h1 : t = 1
    · subst t
      exact ⟨y, by rw [q.target], fun h => (h0 h).elim, fun _ => rfl⟩
    obtain ⟨b,hb⟩ := rangeFactorization_surjective (q t).val
    exact ⟨b,hb,fun h => (h0 h).elim,fun h => (h1 h).elim⟩
  choose p hp a b using lift
  refine ⟨p, a 0 rfl, b 1 rfl, fun t => ?_, h p ?_⟩
  · exact show e (p t) ∈ U i from (hp t).symm ▸ (q t).property
  · exact q.continuous.subtype_val.subtype_val.congr fun t =>
      congrArg Subtype.val (hp t).symm

lemma Step.cover (h : Step f) :
    ∃ (n : ℕ) (s : Fin n → Set B),
      (∀ i, SA ∅ (fun b => b ∈ s i)) ∧
      (∀ b, ∃ i, b ∈ s i) ∧
      ∀ i x y, x ∈ s i → y ∈ s i → f x = f y := by
  obtain ⟨n,s,hs,cov,H⟩ := cover_connect h
  refine ⟨n,s,hs,cov,fun i x y hx hy => ?_⟩
  obtain ⟨p,rfl,rfl,_,a⟩ := H i x y hx hy
  exact a

lemma Step.finite_range {α : Type*} {f : B → α} (h : Step f) : (range f).Finite := by
  obtain ⟨n,s,_,cov,H⟩ := h.cover
  have hf (i : Fin n) : (f '' s i).Finite :=
    Subsingleton.finite (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact H i x y hx hy)
  exact (finite_iUnion hf).subset (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hx⟩ := cov x
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem _ hx⟩)

/-- Switch among semialgebraic functions by a step index. -/
lemma Step.sa_switch {Y : Type*} [SACoord Y] (h : Step f) (g : α → B → Y)
    (hg : ∀ b, SA ∅ (g (f b))) : SA ∅ (fun b => g (f b) b) := by
  obtain ⟨n,s,hs,cov,H⟩ := h.cover
  refine SA.glue s cov hs fun i => ?_
  obtain h₀ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty (s i)
  · exact SA.isEmpty
  · exact ((hg x).restrict (s i)).congr fun b => by rw [H i x b x.property b.property]

lemma Step.sa {P : B → Prop} (h : Step P) : SA ∅ P :=
  h.sa_switch (fun p _ => p) (fun _ => SA.prop_const)

lemma step_iff_sa {P : B → Prop} : Step P ↔ SA ∅ P :=
  ⟨Step.sa, step_of_sa⟩

lemma Step.sa_fiber (h : Step f) (a : α) : SA ∅ (fun b => f b = a) :=
  (h.map (· = a)).sa

lemma step_iff {α : Type*} {f : B → α} :
    Step f ↔ (range f).Finite ∧ ∀ a, SA ∅ (fun b => f b = a) :=
  ⟨fun h => ⟨h.finite_range, h.sa_fiber⟩,
   fun ⟨fin,k⟩ => Step.of_finite fin fun a _ => k a⟩

/-- A step function stabilizes along an ultrafilter. -/
lemma Step.stabilize {D : Type*} (h : Step f) (l : Ultrafilter D) (g : D → B) :
    ∃ a, ∀ᶠ d in (l : Filter D), f (g d) = a := by
  obtain ⟨n,s,_,cov,H⟩ := h.cover
  have : ∃ᶠ d in (l : Filter D), ∃ i, g d ∈ s i :=
    (Eventually.of_forall fun d => cov (g d)).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp this
  obtain ⟨d,hd⟩ := hi.exists
  exact ⟨f (g d), (Ultrafilter.frequently_iff_eventually.mp hi).mono fun _ h => H i _ _ h hd⟩

/-- Do subsequent piecewise arguments assuming a step function fixed. -/
lemma Step.glue_fiber {α : Type*} {f : B → α} {P : (I → B) → Prop}
    (h : Step f)
    (k : ∀ a ∈ range f,
      ∀ᶠ p in paths {b // f b = a}, P (fun t => p t)) :
    ∀ᶠ p in paths B, P p :=
  letI := h.finite_range.fintype
  Tame.glue (fun a : range f => {b | f b = a}) (fun a => h.sa_fiber a)
    (fun b => ⟨⟨_,mem_range_self b⟩,rfl⟩) fun a => k a a.property

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame
