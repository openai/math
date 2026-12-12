module

public import OAI.NumberTheory.Transcendence.Lefschetz.Move
public import OAI.NumberTheory.Transcendence.Lefschetz.Collapse
import OAI.NumberTheory.Transcendence.Lefschetz.Deform

/-! # Pushing into a fibre of a family

A proper family satisfying `CanMove` locally can be deformed into a fibre
over a collapsing base; likewise respecting subspaces, and the argument
can be localized near relevant closed supports.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti.CanMove

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

namespace Aux

private abbrev State (π : X → B) (c : I × B → B) :=
  {z : X × (I × B) // π z.1 = c z.2}

variable {π : X → B} {c : I × B → B}

private abbrev loc (z : State π c) := z.val.1
private abbrev orig (z : State π c) := z.val.2.2
private abbrev ht (z : State π c) := (z.val.2.1 : ℝ)

private def Rel (s : Set X) (b : B) (z z' : State π c) : Prop :=
  (z = z' ∨ ht z < ht z') ∧ orig z' = orig z ∧
    (loc z' ∈ s ↔ loc z ∈ s) ∧ (orig z = b → loc z' = loc z)

variable {s : Set X} {b : B}

section
omit [TopologicalSpace X] [TopologicalSpace B]

private lemma refl (z : State π c) : Rel s b z z :=
  ⟨Or.inl rfl, rfl, Iff.rfl, fun _ ↦ rfl⟩

private lemma trans {z z' z'' : State π c} (r : Rel s b z z') (r' : Rel s b z' z'') :
    Rel s b z z'' := by
  rcases r.1 with rfl|inc
  · exact r'
  rcases r'.1 with rfl|inc'
  · exact r
  exact ⟨Or.inr (inc.trans inc'), r'.2.1.trans r.2.1, r'.2.2.1.trans r.2.2.1,
    fun h ↦ (r'.2.2.2 (r.2.1.trans h)).trans (r.2.2.2 h)⟩

private lemma le_one (z : State π c) : ht z ≤ 1 := z.val.2.1.property.2

private def time (p : I × State π c) : I :=
  ⟨min 1 (ht p.2 + p.1.val),
   le_min zero_le_one (add_nonneg p.2.val.2.1.property.1 p.1.property.1), min_le_left ..⟩

private lemma time_zero (z : State π c) : time (0, z) = z.val.2.1 :=
  Subtype.ext (by change min 1 (ht z + 0) = ht z; rw [add_zero, min_eq_right (le_one z)])

end

private lemma lift_germ (cc : Continuous c) (cb : ∀ t, c (t, b) = b)
    (z : State π c) (hz : CanMove π s (loc z)) :
    ∃ F : I × State π c → State π c, ∀ᶠ p in 𝓝 ((0 : I), z),
      ContinuousAt F p ∧ ht (F p) = (time p).val ∧ Rel s b p.2 (F p) := by
  classical
  obtain ⟨g, hg⟩ := iff_exists.mp hz
  let j (p : I × State π c) := (time p, orig p.2)
  let k p := (loc p.2, c (j p))
  have cj : Continuous j := by unfold j time ht orig; fun_prop
  have ck : Continuous k := by unfold k loc; fun_prop
  have eq : k (0, z) = (loc z, π (loc z)) :=
    Prod.ext rfl (by change c (time (0, z), _) = _; rw [time_zero]; exact z.property.symm)
  rw [← eq] at hg
  have H := ck.continuousAt.tendsto.eventually hg
  let F (p : I × State π c) : State π c :=
    if h : π (g (k p)) = c (j p) then ⟨(g (k p), j p), h⟩ else p.2
  refine ⟨F, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr H] with p hp
  obtain ⟨cg, he, hs, hid⟩ := hp.self_of_nhds
  constructor
  · exact IsInducing.subtypeVal.continuousAt_iff.mpr
      (((cg.comp ck.continuousAt).prodMk cj.continuousAt).congr
        (hp.mono fun q h ↦ by dsimp [F]; rw [dite_eq_left h.2.1]))
  rw [show F p = ⟨(g (k p), j p), he⟩ from dite_eq_left he]
  refine ⟨rfl, ?_, rfl, hs, fun e ↦ hid ?_⟩
  · have le : ht p.2 ≤ (time p).val := le_min (le_one _) (le_add_of_nonneg_right p.1.property.1)
    rcases le.lt_or_eq with lt|e
    · exact Or.inr lt
    have jp : p.2.val.2 = j p := Prod.ext (Subtype.ext e) rfl
    refine Or.inl (Subtype.ext (Prod.ext (hid ?_).symm jp))
    exact (p.2.property.trans (congrArg c jp)).symm
  · refine Eq.trans ?_ p.2.property.symm
    change c (time p, orig p.2) = c (p.2.val.2.1, orig p.2)
    rw [e, cb, cb]

private lemma step (cc : Continuous c) (cb : ∀ t, c (t, b) = b)
    (z : State π c) (hz : CanMove π s (loc z)) :
    ∃ F : I × State π c → State π c,
      (∀ᶠ y in 𝓝 z, F (0, y) = y ∧ ∀ t, ContinuousAt F (t, y) ∧ Rel s b y (F (t, y))) ∧
      (ht z < ht (F (1, z)) ∨ ∀ᶠ y in 𝓝 z, ht (F (1, y)) = 1) := by
  obtain ⟨g, hg⟩ := lift_germ cc cb z hz
  obtain ⟨U, hu, V, hv, h⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨e, he, he'⟩ := exists_between (lt_min hr zero_lt_one)
  let a : I := ⟨e, he.le, (lt_min_iff.mp he').2.le⟩
  have ha (t) : a * t ∈ U := by
    apply hrU
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(a * t).val - 0| < r
    rw [sub_zero, abs_of_nonneg (a * t).property.1]
    exact lt_of_le_of_lt (show (a * t).val ≤ a.val from unitInterval.mul_le_left)
      (lt_min_iff.mp he').1
  let k (p : I × State π c) := (a * p.1, p.2)
  have H {y} (hy : y ∈ V) (t) := h (show k (t, y) ∈ U ×ˢ V from ⟨ha t, hy⟩)
  have endpt {y} (hy : y ∈ V) :
      ht ((g ∘ k) (1, y)) = min 1 (ht y + e) := by
    rw [Function.comp_apply, (H hy 1).2.1]
    dsimp [k]; rw [mul_one]; rfl
  refine ⟨g ∘ k, ?_, ?_⟩
  · filter_upwards [hv] with y hy
    have ck : Continuous k := by unfold k; fun_prop
    refine ⟨?_, fun t ↦ ⟨(H hy t).1.comp ck.continuousAt, (H hy t).2.2⟩⟩
    have h₀ := H hy 0
    change g (a * 0, y) = _
    dsimp [k] at h₀
    rw [mul_zero] at h₀ ⊢
    rw [time_zero] at h₀
    exact (h₀.2.2.1.resolve_right (not_lt_of_ge h₀.2.1.le)).symm
  · rcases (le_one z).lt_or_eq with lt|eq
    · rw [endpt (mem_of_mem_nhds hv)]
      exact Or.inl (lt_min lt (lt_add_of_pos_right _ he))
    · right
      have ev : ∀ᶠ y in 𝓝 z, 1 < ht y + e :=
        (isOpen_lt (continuous_const (y := (1 : ℝ)))
          (show Continuous (fun y : State π c ↦ ht y + e) by unfold ht; fun_prop)).eventually_mem
          (show 1 < ht z + e by rw [eq]; exact lt_add_of_pos_right _ he)
      filter_upwards [ev, hv] with y lt hy
      rw [endpt hy, min_eq_left lt.le]

end Aux

open Aux

variable [CompactSpace X] [CompactSpace B] [T2Space X] [T2Space B]
    {π : X → B} {s : Set X} {b : B}

private lemma flow_aux (cp : Continuous π) (hb : Collapses b)
    (K : Set X) (ck : IsClosed K) (casesK : K = univ ∨ K = s)
    (move : ∀ x ∈ K, CanMove π s x) :
    ∃ F : I × X → X, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      (∀ t x, F (t, x) ∈ s ↔ x ∈ s) ∧
      (∀ t x, π x = b → F (t, x) = x) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, π (F (1, y)) = b) := by
  obtain ⟨c, cc, c₀, c₁, cb⟩ := Collapses.iff_exists.mp hb
  have : CompactSpace (State π c) :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (cp.comp continuous_fst) (cc.comp continuous_snd)).isCompact
  have cl : Continuous (loc : State π c → X) := continuous_subtype_val.fst
  have stable {z z' : State π c} (h : Rel s b z z') : loc z ∈ K → loc z' ∈ K := by
    rcases casesK with rfl|rfl
    · exact fun _ ↦ mem_univ _
    · exact h.2.2.1.mpr
  have good {z z' : State π c} (h : Rel s b z z') (hz : ht z = 1) : ht z' = 1 := by
    rcases h.1 with e|lt
    · exact e ▸ hz
    · rw [hz] at lt
      exact absurd lt (not_lt_of_ge (Aux.le_one _))
  obtain ⟨F, cF, F₀, r, win⟩ := deform ht {z | ht z = 1} (loc ⁻¹' K) (Rel s b)
    (by unfold ht; fun_prop) (ck.preimage cl).isCompact
    Aux.refl Aux.trans (fun h ↦ h.1) good (fun h hz ↦ Or.inl (stable h hz))
    (fun z hz ↦ step cc cb z (move _ hz))
  let i (x : X) : State π c := ⟨(x, 0, π x), (c₀ _).symm⟩
  have ci : Continuous i := by unfold i; fun_prop
  refine ⟨fun p ↦ loc (F (p.1, i p.2)), by fun_prop, fun x ↦ ?_,
    fun t x ↦ (r t (i x)).2.2.1, fun t x ↦ (r t (i x)).2.2.2, fun x hx ↦ ?_⟩
  · exact congrArg loc (F₀ (i x))
  · filter_upwards [ci.continuousAt.tendsto.eventually (win (i x) hx)] with y hy
    let z := F (1, i y)
    have e : z.val.2 = (1, z.val.2.2) := Prod.ext (Subtype.ext hy) rfl
    exact z.property.trans ((congrArg c e).trans (c₁ _))

/-- Deformation retraction to the fibre, preserving a subset. -/
public lemma flow (cp : Continuous π) (hb : Collapses b)
    (move : ∀ x, CanMove π s x) :
    ∃ F : I × X → X, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      (∀ t x, F (t, x) ∈ s ↔ x ∈ s) ∧
      (∀ t x, π x = b → F (t, x) = x) ∧
      (∀ x, π (F (1, x)) = b) := by
  obtain ⟨F, cf, f₀, mem, fix, f₁⟩ :=
    flow_aux cp hb univ isClosed_univ (Or.inl rfl) (fun x _ ↦ move x)
  exact ⟨F, cf, f₀, mem, fix, fun x ↦ (f₁ x (mem_univ _)).self_of_nhds⟩

/-- If we only have movement near a closed subset, we can still deform to
bring a neighbourhood of it into the fibre. -/
public lemma flow_near (cp : Continuous π) (hb : Collapses b) (cs : IsClosed s)
    (move : ∀ x ∈ s, CanMove π s x) :
    ∃ F : I × X → X, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      (∀ t x, F (t, x) ∈ s ↔ x ∈ s) ∧
      (∀ t x, π x = b → F (t, x) = x) ∧
      (∀ x ∈ s, ∀ᶠ y in 𝓝 x, π (F (1, y)) = b) :=
  flow_aux cp hb s cs (Or.inr rfl) move

end OAI.NumberTheory.Transcendence.Betti.CanMove
