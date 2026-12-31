module

public import OAI.NumberTheory.Langlands.RS.RestrictedLift
public import OAI.NumberTheory.Langlands.PlacesDefs
import OAI.NumberTheory.Langlands.PlacesBasic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
Interpolation of multilinear forms in finite and arch places.

Families of scalar multilinear forms on tuples indexed by places;
jointly continuous in the arch slots, locally bounded uniformly.
Given families defined on generators, extension can be shown from
the arch-slot case alone (no algebraic cross conditions):
first fix finite generators and show good extension in all arch slots;
separately check finite slot linearity on generators everywhere.
-/

@[expose] public section

open Filter Topology Function NumberField

namespace OAI.NumberTheory.Langlands.RS

variable {F : Type} [Field F] [NumberField F] {U V : Place F → Type}

abbrev ArchTuple (V : Place F → Type) := ∀ v, V (.infinite v)
abbrev FinTuple (V : Place F → Type) := ∀ v, V (.finite v)

abbrev archPart (x : ∀ v, V v) : ArchTuple V := fun v => x (.infinite v)
abbrev finPart (x : ∀ v, V v) : FinTuple V := fun v => x (.finite v)

def gather (a : FinTuple V) (b : ArchTuple V) : ∀ v, V v
  | .finite v => a v
  | .infinite v => b v

lemma gather_parts (x : ∀ v, V v) :
    gather (finPart x) (archPart x) = x :=
  funext fun | .finite _ => rfl | .infinite _ => rfl

lemma update_finite [DecidableEq (Place F)] [DecidableEq (FinPlace F)]
    (x : ∀ v, V v) (v) (y : V (.finite v)) :
    update x (.finite v) y = gather (update (finPart x) v y) (archPart x) := by
  funext w
  cases w with
  | finite w =>
    change _ = update (finPart x) v y w
    by_cases hw : w = v
    · subst w; simp
    · rw [update_of_ne (by simpa using hw), update_of_ne hw]
  | infinite w =>
    rw [update_of_ne (by simp)]
    rfl

lemma update_infinite [DecidableEq (Place F)] [DecidableEq (InfinitePlace F)]
    (x : ∀ v, V v) (v) (y : V (.infinite v)) :
    update x (.infinite v) y = gather (finPart x) (update (archPart x) v y) := by
  funext w
  cases w with
  | finite w =>
    rw [update_of_ne (by simp)]
    rfl
  | infinite w =>
    change _ = update (archPart x) v y w
    by_cases hw : w = v
    · subst w; simp
    · rw [update_of_ne (by simpa using hw), update_of_ne hw]

/-- Joint continuity in arch slots. -/
structure IsForm [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    [∀ v, TopologicalSpace (V v)] (J : (∀ v, V v) → ℂ) : Prop where
  linear [DecidableEq (Place F)] (v) : LinearSlot ℂ J v
  arch (a) : Continuous fun b => J (gather a b)

variable [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)] [∀ v, TopologicalSpace (V v)]
  {M : Type}

structure IsFamily (J : M → (∀ v, V v) → ℂ) : Prop where
  form (m) : IsForm (J m)
  bounded (a : FinTuple V) (b : ArchTuple V) :
    ∃ C : ℝ, ∀ᶠ b' in 𝓝 b, ∀ m, ‖J m (gather a b')‖ ≤ C

structure ArchFamily (f : M → ArchTuple V → ℂ) : Prop where
  linear [DecidableEq (InfinitePlace F)] (m) (v) : LinearSlot ℂ (f m) v
  continuous (m) : Continuous (f m)
  bounded (b : ArchTuple V) : ∃ C : ℝ, ∀ᶠ b' in 𝓝 b, ∀ m, ‖f m b'‖ ≤ C

variable (M V) in
private def archModule : Submodule ℂ (M → ArchTuple V → ℂ) where
  carrier := {f | ArchFamily f}
  zero_mem' := {
    linear := fun _ _ _ => ⟨0, fun _ => rfl⟩
    continuous := fun _ => continuous_const
    bounded := fun _ => ⟨0, .of_forall fun _ _ => by simp⟩ }
  add_mem' {f g} hf hg := by
    change ArchFamily f at hf
    change ArchFamily g at hg
    refine ⟨?_, fun m => (hf.continuous m).add (hg.continuous m), ?_⟩
    · intro _ m v x
      obtain ⟨L, hL⟩ := hf.linear m v x
      obtain ⟨L', hL'⟩ := hg.linear m v x
      exact ⟨L+L', fun _ => congrArg₂ (·+·) (hL _) (hL' _)⟩
    · intro b
      obtain ⟨C, hC⟩ := hf.bounded b
      obtain ⟨D, hD⟩ := hg.bounded b
      refine ⟨C+D, ?_⟩
      filter_upwards [hC, hD] with b' hc hd m using
        (norm_add_le _ _).trans (add_le_add (hc m) (hd m))
  smul_mem' c f hf := by
    change ArchFamily f at hf
    refine ⟨?_, fun m => (hf.continuous m).const_smul c, ?_⟩
    · intro _ m v x
      obtain ⟨L, hL⟩ := hf.linear m v x
      exact ⟨c • L, fun _ => congrArg (c • ·) (hL _)⟩
    · intro b
      obtain ⟨C, hC⟩ := hf.bounded b
      refine ⟨‖c‖ * C, ?_⟩
      filter_upwards [hC] with b' hc m
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hc m) (norm_nonneg _)

private lemma section_on_range {E D : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup D] [Module ℂ D] (r : E →ₗ[ℂ] D) :
    ∃ T : D →ₗ[ℂ] E, ∀ y ∈ r.range, r (T y) = y := by
  obtain ⟨t, ht⟩ := r.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr r.surjective_rangeRestrict)
  obtain ⟨T, hT⟩ := t.exists_extend
  refine ⟨T, fun y hy => ?_⟩
  let x : r.range := ⟨y, hy⟩
  have : T y = t x := DFunLike.congr_fun hT x
  rw [this]
  exact congrArg Subtype.val (DFunLike.congr_fun ht x)

/-- Extend from generator sets U(v). -/
theorem interpolate [DecidableEq (Place F)]
    (φ : ∀ v, U v → V v) (b : ∀ v, U v)
    (hφ : ∀ v, Submodule.span ℂ (Set.range (φ (.finite v))) = ⊤)
    (f : M → (∀ v, U v) → ℂ)
    (hf : ∀ m v x, ∃ L : V (.finite v) →ₗ[ℂ] ℂ, ∀ y,
      f m (update x (.finite v) y) = L (φ _ y))
    (ha : ∀ x : FinTuple U, (∀ᶠ v in cofinite, x v = b (.finite v)) →
      ∃ g, ArchFamily g ∧ ∀ m y, g m (fun v => φ (.infinite v) (y v)) = f m (gather x y)) :
    ∃ J, IsFamily J ∧ ∀ m (x : ∀ v, U v), (∀ᶠ v in cofinite, x v = b v) →
      J m (fun v => φ v (x v)) = f m x := by
  classical
  -- Split restriction from good arch families to tables of values on arch generators.
  let r : archModule V M →ₗ[ℂ] (M → ArchTuple U → ℂ) :=
    { toFun := fun g m y => g.val m (fun v => φ (.infinite v) (y v))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨T, hT⟩ := section_on_range r
  -- Lift finite slots with values in good arch families.
  obtain ⟨j, hL, hM, -⟩ := RestrictedLift.exists_extension (fun v => φ (.finite v))
    hφ (finPart b) (fun x => T (fun m y => f m (gather x y))) (by
      intro v x
      choose L hL using fun m y => hf m v (gather x y)
      refine ⟨T.comp (LinearMap.pi fun m => LinearMap.pi (L m)), fun z => ?_⟩
      apply congrArg T
      funext m y
      exact update_finite (gather x y) v z ▸ hL m y z)
  have hA (x) : ArchFamily (j x).val := (j x).property
  refine ⟨fun m x => (j (finPart x)).val m (archPart x),
    ⟨fun m => ⟨?_, fun a => (hA a).continuous m⟩, fun a => (hA a).bounded⟩, ?_⟩
  · intro _ v x
    cases v with
    | finite v =>
      let eval : archModule V M →ₗ[ℂ] ℂ :=
        { toFun := fun g => g.val m (archPart x)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      obtain ⟨L, hL⟩ := hL v (finPart x)
      refine ⟨eval.comp L, fun y => ?_⟩
      rw [update_finite]
      exact congrArg eval (hL y)
    | infinite v =>
      obtain ⟨L, hL⟩ := (hA (finPart x)).linear m v (archPart x)
      exact ⟨L, fun y => by rw [update_infinite]; exact hL y⟩
  · intro m x hx
    let p := finPart x
    have hp := Place.eventually_iff_finite.mp hx
    let table m y := f m (gather p y)
    obtain ⟨g, hg, he⟩ := ha p hp
    have ht := hT table ⟨⟨g, hg⟩, funext fun m => funext (he m)⟩
    rw [← hM p hp] at ht
    exact (congrFun (congrFun ht m) (archPart x)).trans (congrArg (f m) (gather_parts x))

lemma IsForm.continuous_slot [∀ v, DiscreteTopology (V (.finite v))]
    [DecidableEq (Place F)] {f : (∀ v, V v) → ℂ} (hf : IsForm f) (x) (v) :
    Continuous (fun y => f (update x v y)) := by
  classical
  cases v with
  | finite => exact continuous_of_discreteTopology
  | infinite v =>
    simp only [update_infinite]
    exact (hf.arch _).comp (continuous_const.update v continuous_id')

/-- Uniqueness on restricted tuples. -/
theorem IsForm.ext_of_total [∀ v, DiscreteTopology (V (.finite v))]
    (φ : ∀ v, U v → V v) (b : ∀ v, U v)
    (hφ : ∀ v, Dense (Submodule.span ℂ (Set.range (φ v)) : Set (V v)))
    {f g : (∀ v, V v) → ℂ} (hf : IsForm f) (hg : IsForm g)
    (he : ∀ x : ∀ v, U v, (∀ᶠ v in cofinite, x v = b v) →
      f (fun v => φ v (x v)) = g (fun v => φ v (x v)))
    (y) (hy : ∀ᶠ v in cofinite, y v = φ v (b v)) :
    f y = g y := by
  classical
  let t := (eventually_cofinite.mp hy).toFinset
  refine RestrictedLift.induction_finset φ b t (fun y => f y = g y)
    (fun x hx => he x (t.eventually_cofinite_notMem.mono hx)) ?_ y (by simp [t])
  intro v _ x hx
  have hs : Set.EqOn (fun z => f (update x v z)) (fun z => g (update x v z))
      (Submodule.span ℂ (Set.range (φ v)) : Set (V v)) := by
    obtain ⟨L, hL⟩ := hf.linear v x
    obtain ⟨M', hM⟩ := hg.linear v x
    rw [funext hL, funext hM]
    exact LinearMap.eqOn_span (by
      rintro _ ⟨p, rfl⟩
      rw [← hL, ← hM, hx])
  have hc := hs.closure (hf.continuous_slot x v) (hg.continuous_slot x v)
  simpa using hc (hφ v (x v))

namespace IsForm

variable {f : (∀ v, V v) → ℂ} (hf : IsForm f)
include hf

lemma scale [DecidableEq (Place F)] (x) (v) (c : ℂ) :
    f (update x v (c • x v)) = c * f x := by
  obtain ⟨L, hL⟩ := hf.linear v x
  rw [hL, map_smul, ← hL, update_eq_self, smul_eq_mul]

lemma scales (c : Place F → ℂ) (hc : ∀ᶠ v in cofinite, c v = 1) (x) :
    f (fun v => c v • x v) = (∏ᶠ v, c v) * f x := by
  classical
  let t := (eventually_cofinite.mp hc).toFinset
  have h (s : Finset (Place F)) :
      f (fun v => if v ∈ s then c v • x v else x v) = (∏ v ∈ s, c v) * f x := by
    induction s using Finset.induction with
    | empty => simp
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, mul_assoc, ← ih, ← hf.scale _ v]
      congr 1
      funext w
      by_cases e : w = v
      · subst w; simp [hv]
      · simp [e]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := t) (by simp [t, mulSupport]), ← h]
  congr 1
  funext v
  simp only [t, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split
  · rfl
  · rename_i h'
    rw [not_not.mp h', one_smul]

lemma smul (c : ℂ) : IsForm (fun x => c * f x) where
  linear v x := by
    obtain ⟨L, hL⟩ := hf.linear v x
    exact ⟨c • L, fun _ => congrArg (c * ·) (hL _)⟩
  arch a := continuous_const.mul (hf.arch a)

lemma comp [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)] [∀ v, TopologicalSpace (U v)]
    (T : ∀ v, U v →ₗ[ℂ] V v)
    (hc : ∀ v, Continuous (T (.infinite v))) :
    IsForm (fun x => f (fun v => T v (x v))) where
  linear v x := by
    obtain ⟨L, hL⟩ := hf.linear v (fun w => T w (x w))
    refine ⟨L.comp (T v), fun y => ?_⟩
    rw [LinearMap.comp_apply, ← hL]
    beta_reduce
    congr 1
    funext w
    by_cases e : w = v
    · subst w; simp
    · simp [e]
  arch a := by
    refine ((hf.arch (fun v => T (.finite v) (a v))).comp
      (continuous_pi fun v => (hc v).comp (continuous_apply v))).congr ?_
    intro b
    exact congrArg f (funext fun | .finite _ => rfl | .infinite _ => rfl)

end IsForm

variable {α : Type} {l : Filter α}

/-- Variation only at the arch places (finite tuple is jointly locally constant). -/
structure Varies {W : Place F → Type} [∀ v, TopologicalSpace (W v)]
    (X : α → ∀ v, W v) (l : Filter α) (x : ∀ v, W v) : Prop where
  atPlace (v) : Tendsto (fun a => X a v) l (𝓝 (x v))
  fixed : ∀ᶠ a in l, finPart (X a) = finPart x

omit [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)] in
lemma Varies.update [DecidableEq (Place F)] [∀ v, DiscreteTopology (V (.finite v))]
    (x : ∀ v, V v) (w) {Y : α → V w} {y} (hy : Tendsto Y l (𝓝 y)) :
    Varies (fun a => update x w (Y a)) l (update x w y) where
  atPlace v := by
    by_cases e : v = w
    · subst v; simpa using hy
    · simp only [update_of_ne e]
      exact tendsto_const_nhds
  fixed := by
    cases w with
    | finite w =>
      have he : ∀ᶠ a in l, Y a = y :=
        hy.eventually (show ∀ᶠ z in 𝓝 y, z = y by simp [nhds_discrete])
      filter_upwards [he] with a ha
      rw [ha]
    | infinite w =>
      classical
      simp_rw [update_infinite]
      exact .of_forall (fun _ => rfl)

omit [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)] in
lemma Varies.map [∀ v, TopologicalSpace (U v)] {X : α → ∀ v, V v} {x}
    (h : Varies X l x) (T : ∀ v, V v → U v) (hc : ∀ v, Continuous (T v)) :
    Varies (fun a v => T v (X a v)) l (fun v => T v (x v)) where
  atPlace v := ((hc v).tendsto _).comp (h.atPlace v)
  fixed := h.fixed.mono (fun _ ha => funext fun _ => congrArg (T _) (congrFun ha _))

variable {X : α → ∀ v, V v} {x : ∀ v, V v}

lemma IsForm.tendsto {f : (∀ v, V v) → ℂ} (hf : IsForm f) (h : Varies X l x) :
    Tendsto (fun a => f (X a)) l (𝓝 (f x)) := by
  have h' : Tendsto (fun a => archPart (X a)) l (𝓝 (archPart x)) :=
    tendsto_pi_nhds.mpr (fun _ => h.atPlace _)
  rw [← gather_parts x]
  refine (((hf.arch _).tendsto _).comp h').congr' ?_
  filter_upwards [h.fixed] with a ha
  exact congrArg f (by rw [← ha, gather_parts])

lemma IsFamily.bounded_varies {J : M → (∀ v, V v) → ℂ}
    (hJ : IsFamily J) (h : Varies X l x) :
    ∃ C : ℝ, ∀ᶠ a in l, ∀ m, ‖J m (X a)‖ ≤ C := by
  have h' : Tendsto (fun a => archPart (X a)) l (𝓝 (archPart x)) :=
    tendsto_pi_nhds.mpr (fun _ => h.atPlace _)
  obtain ⟨C, hC⟩ := hJ.bounded (finPart x) (archPart x)
  refine ⟨C, ?_⟩
  filter_upwards [h'.eventually hC, h.fixed] with a ha he
  rwa [← he, gather_parts] at ha

end OAI.NumberTheory.Langlands.RS
