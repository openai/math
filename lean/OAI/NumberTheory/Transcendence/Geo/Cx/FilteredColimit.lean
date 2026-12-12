module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Basic
public import Mathlib.Order.DirectedInverseSystem

/-!
# Filtered colimit predicates

`IsDirectLimit` is the predicate on a directed system and a cocone
that exhibits the cocone point as direct limit (of types).
We have use for this formulation in the continuity theorem for tower
cohomology, especially because of the flexibility with universes.
`IsDirectLimit.directLimit` relates to the explicit construction
`DirectLimit` of Mathlib. `desc` gives the universal property directly.

`Cx.IsHColim` means a directed colimit on cohomology groups, and
`Cx.IsEColim` means a directed colimit of cochain complexes (degreewise).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {I : Type*} [Preorder I]

section Direct

variable {A : I → Type*} {L : Type*}

/-- The system is coherent and the cocone maps exhibit `L` as direct limit,
assuming `[IsDirectedOrder I]`. -/
structure IsDirectLimit (step : ∀ ⦃i j⦄, i ≤ j → A i → A j) (ι : ∀ i, A i → L) : Prop where
  step_refl (i) (x : A i) : step le_rfl x = x
  step_trans {i j k} (h : i ≤ j) (h' : j ≤ k) (x : A i) :
    step (h.trans h') x = step h' (step h x)
  comm {i j} (h : i ≤ j) (x : A i) : ι j (step h x) = ι i x
  surj (z : L) : ∃ i x, ι i x = z
  eq {i} {x y : A i} : ι i x = ι i y → ∃ j h, @step i j h x = step h y

namespace IsDirectLimit

variable {step : ∀ ⦃i j⦄, i ≤ j → A i → A j} {ι : ∀ i, A i → L}
variable (H : IsDirectLimit step ι)
include H

theorem directedSystem : DirectedSystem A step where
  map_self := H.step_refl
  map_map _ _ _ h h' x := (H.step_trans h h' x).symm

theorem ext {M : Sort*} (f g : L → M) (h : ∀ i x, f (ι i x) = g (ι i x)) : f = g := by
  funext z
  obtain ⟨i, x, rfl⟩ := H.surj z
  exact h i x

omit H in
theorem of_bijective [Nonempty I]
    (comm : ∀ {i j} (h : i ≤ j) x, ι j (step h x) = ι i x)
    (bijective : ∀ i, Function.Bijective (ι i)) :
    IsDirectLimit step ι where
  step_refl i x := (bijective i).injective (comm _ _)
  step_trans _ _ _ := (bijective _).injective (by rw [comm, comm, comm])
  comm := comm
  surj z := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i, (bijective i).surjective z⟩
  eq {i _ _} e := by
    obtain rfl := (bijective i).injective e
    exact ⟨i, le_rfl, rfl⟩

section

variable {A' : I → Type*} {L' : Type*}
    {s : ∀ ⦃i j⦄, i ≤ j → A' i → A' j} {t : ∀ i, A' i → L'}
variable (f : ∀ i, A i → A' i) (g : L → L')
    (hs : ∀ {i j} (e : i ≤ j) x, s e (f i x) = f j (step e x))
    (ht : ∀ i x, t i (f i x) = g (ι i x))
include hs ht

theorem transfer (hf : ∀ i, Function.Surjective (f i)) (hg : Function.Bijective g) :
    IsDirectLimit s t where
  step_refl i x := by obtain ⟨x, rfl⟩ := hf i x; rw [hs, H.step_refl]
  step_trans h e x := by
    obtain ⟨x, rfl⟩ := hf _ x
    rw [hs, hs, hs, H.step_trans h e]
  comm h x := by
    obtain ⟨x, rfl⟩ := hf _ x
    rw [hs, ht, ht, H.comm]
  surj z := by
    obtain ⟨z, rfl⟩ := hg.surjective z
    obtain ⟨i, x, rfl⟩ := H.surj z
    exact ⟨i, _, ht i x⟩
  eq {i x y} e := by
    obtain ⟨x, rfl⟩ := hf i x
    obtain ⟨y, rfl⟩ := hf i y
    rw [ht, ht] at e
    obtain ⟨j, h, w⟩ := H.eq (hg.injective e)
    exact ⟨j, h, by rw [hs, hs, w]⟩

omit H in
theorem transfer_iff (hf : ∀ i, Function.Bijective (f i)) (hg : Function.Bijective g) :
    IsDirectLimit step ι ↔ IsDirectLimit s t := by
  refine ⟨fun H => H.transfer f g hs ht (fun i => (hf i).surjective) hg, ?_⟩
  let F i := Equiv.ofBijective _ (hf i)
  let G := Equiv.ofBijective _ hg
  intro H
  refine H.transfer (fun i => (F i).symm) G.symm ?_ ?_
    (fun i => (F i).symm.surjective) G.symm.bijective
  · intro i j e x
    apply (F j).injective
    rw [Equiv.apply_symm_apply]
    simpa using (show s e (F i ((F i).symm x)) = F j _ from hs e _).symm
  · intro i x
    apply G.injective
    rw [Equiv.apply_symm_apply]
    simpa using (show t i (F i ((F i).symm x)) = G _ from ht i _).symm

end

variable [IsDirectedOrder I]

theorem eq_iff {i j} {x : A i} {y : A j} :
    ι i x = ι j y ↔ ∃ (k : I) (h : i ≤ k) (h' : j ≤ k), step h x = step h' y := by
  constructor
  · intro e
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    rw [← H.comm hi, ← H.comm hj] at e
    obtain ⟨k', h, e'⟩ := H.eq e
    exact ⟨k', hi.trans h, hj.trans h, by rw [H.step_trans hi h, H.step_trans hj h, e']⟩
  · rintro ⟨k, hi, hj, e⟩
    rw [← H.comm hi, ← H.comm hj, e]

theorem surj_ge (i : I) (z : L) : ∃ j ≥ i, ∃ x, ι j x = z := by
  obtain ⟨j, x, rfl⟩ := H.surj z
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  exact ⟨k, hi, step hj x, H.comm _ _⟩

theorem surj₂ (x y : L) : ∃ i a b, ι i a = x ∧ ι i b = y := by
  obtain ⟨i, a, rfl⟩ := H.surj x
  obtain ⟨j, h, b, rfl⟩ := H.surj_ge i y
  exact ⟨j, step h a, b, H.comm _ _, rfl⟩

section

variable {M : Type*} (f : ∀ i, A i → M) (hf : ∀ {i j} (h : i ≤ j) x, f j (step h x) = f i x)
include hf

theorem exists_desc (z : L) : ∃ y : M, ∀ i x, ι i x = z → y = f i x := by
  obtain ⟨i, x, rfl⟩ := H.surj z
  refine ⟨f i x, ?_⟩
  intro j x' e
  obtain ⟨k, h, h', e'⟩ := H.eq_iff.mp e
  rw [← hf h', ← hf h, e']

def desc (z : L) : M := (H.exists_desc f hf z).choose

@[simp] theorem desc_ι (i : I) (x : A i) : H.desc f hf (ι i x) = f i x :=
  (H.exists_desc f hf _).choose_spec i x rfl

end

theorem bijective {M : Type*} (f : L → M) (hf : IsDirectLimit step (fun i x => f (ι i x))) :
    Function.Bijective f := by
  constructor
  · intro x y h
    obtain ⟨i, a, b, rfl, rfl⟩ := H.surj₂ x y
    exact H.eq_iff.mpr (hf.eq_iff.mp h)
  · intro y
    obtain ⟨i, a, rfl⟩ := hf.surj y
    exact ⟨_, rfl⟩

omit H in
theorem directLimit (A : I → Type*) {T : ∀ ⦃i j : I⦄, i ≤ j → Sort*}
    (f : ∀ i j (h : i ≤ j), T h)
    [∀ ⦃i j⦄ (h : i ≤ j), FunLike (T h) (A i) (A j)]
    [DirectedSystem A (f · · ·)] :
    IsDirectLimit (A := A) (f · · ·) (fun i x => (⟦⟨i, x⟩⟧ : DirectLimit A f)) where
  step_refl i x := DirectedSystem.map_self' f x
  step_trans h h' x := (DirectedSystem.map_map' f h h' x).symm
  comm h x := DirectLimit.mk_apply _ _ x h
  surj z := by
    obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk f z
    exact ⟨i, x, rfl⟩
  eq h := by
    obtain ⟨k, e, _, w⟩ := Quotient.exact h
    exact ⟨k, e, w⟩

end IsDirectLimit

end Direct

namespace IsDirectLimit

variable {A : I → Type*} [∀ i, AddCommGroup (A i)] {L : Type*} [AddCommGroup L]
variable {step : ∀ ⦃i j⦄, i ≤ j → A i →+ A j} {ι : ∀ i, A i →+ L}

/-- Convenience notation in the additive case. -/
abbrev Add (step : ∀ ⦃i j⦄, i ≤ j → A i →+ A j) (ι : ∀ i, A i →+ L) : Prop :=
  IsDirectLimit (fun _ _ h => step h) (fun i => ι i)

theorem of_add
    (step_refl : ∀ i x, step (le_refl i) x = x)
    (step_trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k) x, step (h.trans e) x = step e (step h x))
    (comm : ∀ {i j} (h : i ≤ j) x, ι j (step h x) = ι i x)
    (surj : ∀ z, ∃ i x, ι i x = z)
    (zero : ∀ {i x}, ι i x = 0 → ∃ (j : I) (h : i ≤ j), step h x = 0) :
    Add step ι :=
  ⟨step_refl, step_trans, comm, surj, by
    intro i x y e
    obtain ⟨j, h, w⟩ := zero (i := i) (x := x-y) (by rw [map_sub, e, sub_self])
    exact ⟨j, h, by rwa [map_sub, sub_eq_zero] at w⟩⟩

theorem eq_zero (H : Add step ι) {i x} (e : ι i x = 0) :
    ∃ (j : I) (h : i ≤ j), step h x = 0 := by
  simpa using H.eq (e.trans (map_zero _).symm)

section
variable [IsDirectedOrder I] (H : Add step ι) {M : Type*} [AddCommGroup M]
variable (f : ∀ i, A i →+ M) (hf : ∀ {i j} (h : i ≤ j) x, f j (step h x) = f i x)

def descAdd : L →+ M where
  toFun := H.desc (fun i => f i) hf
  map_zero' := by
    obtain ⟨i, _⟩ := H.surj 0
    rw [← map_zero (ι i), desc_ι]
    exact map_zero _
  map_add' x y := by
    obtain ⟨i, a, b, rfl, rfl⟩ := H.surj₂ x y
    rw [← map_add, desc_ι, desc_ι, desc_ι, map_add]

@[simp] theorem descAdd_ι (i : I) (x : A i) :
    H.descAdd f hf (ι i x) = f i x :=
  H.desc_ι (fun i => f i) hf _ _

end
end IsDirectLimit

namespace Cx

variable {X : I → Cx} {L : Cx}
variable (step : ∀ ⦃i j⦄, i ≤ j → (X i ⟶ₖ X j)) (ι : ∀ i, X i ⟶ₖ L)

/-- The cohomology in each degree forms a direct limit.
Only assumes functorial identities for maps on cohomology. -/
def IsHColim : Prop :=
  ∀ b : ℤ, IsDirectLimit.Add (fun _ _ h => (step h).H b) (fun i => (ι i).H b)

/-- Direct limit degree by degree. -/
def IsEColim : Prop :=
  ∀ b : ℤ, IsDirectLimit.Add (fun _ _ h => (step h).f b) (fun i => (ι i).f b)

variable {step ι}

namespace IsEColim

variable (H : IsEColim step ι)
include H

theorem step_refl (i : I) : step (le_refl i) = .id _ :=
  Hom.ext fun b => (H b).step_refl i

theorem step_trans {i j k : I} (h : i ≤ j) (e : j ≤ k) :
    step (h.trans e) = (step e).comp (step h) :=
  Hom.ext fun b => (H b).step_trans h e

theorem comm {i j : I} (h : i ≤ j) : (ι j).comp (step h) = ι i :=
  Hom.ext fun b => (H b).comm h

theorem cycle_surj {b : ℤ} {x : L.E b} (hx : L.Cycle x) :
    ∃ i y, (X i).Cycle y ∧ (ι i).f b y = x := by
  obtain ⟨i, y, rfl⟩ := (H b).surj x
  rw [Cycle, Hom.comm] at hx
  obtain ⟨j, e, w⟩ := (H _).eq_zero hx
  exact ⟨j, (step e).f b y, by rw [Cycle, Hom.comm, w], (H b).comm e y⟩

variable [IsDirectedOrder I]

theorem bdry {b : ℤ} {i} {x : (X i).E b} (hx : L.Bdry ((ι i).f b x)) :
    ∃ (j : I) (e : i ≤ j), (X j).Bdry ((step e).f b x) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨j, z, rfl⟩ := (H _).surj y
  rw [Hom.comm] at hy
  obtain ⟨k, h, e, w⟩ := (H b).eq_iff.mp hy
  exact ⟨k, e, (step h).f _ z, by rw [Hom.comm, w]⟩

/-- Cohomology commutes with directed colimits of complexes. -/
theorem isHColim : IsHColim step ι := by
  intro b
  refine IsDirectLimit.of_add ?_ ?_ ?_ ?_ ?_
  · intro i x
    rw [H.step_refl, Hom.id_H]
    rfl
  · intro i j k h e x
    rw [H.step_trans h e, Hom.comp_H]
    rfl
  · intro i j h x
    rw [← H.comm h, Hom.comp_H]
    rfl
  · intro z
    obtain ⟨x, hx, rfl⟩ := cl_surj z
    obtain ⟨i, y, hy, rfl⟩ := H.cycle_surj hx
    exact ⟨i, (X i).cl y, (ι i).H_cl hy⟩
  · intro i x h
    obtain ⟨y, hy, rfl⟩ := cl_surj x
    rw [Hom.H_cl _ hy, cl_eq_zero (hy.map _)] at h
    obtain ⟨j, e, w⟩ := H.bdry h
    exact ⟨j, e, by rwa [Hom.H_cl _ hy, cl_eq_zero (hy.map _)]⟩

variable {M : Cx} (g : ∀ i, X i ⟶ₖ M)
    (hg : ∀ {i j} (h : i ≤ j), (g j).comp (step h) = g i)

omit H [IsDirectedOrder I] in
include hg in
theorem desc_compat (b) {i j} (h : i ≤ j) (x) :
    (g j).f b ((step h).f b x) = (g i).f b x := congrArg (fun φ => φ.f b x) (hg h)

def desc : L ⟶ₖ M where
  f b := (H b).descAdd (fun i => (g i).f b) (desc_compat g hg b)
  comm := by
    intro a b h x
    obtain ⟨i, y, rfl⟩ := (H a).surj x
    rw [Hom.comm, (H a).descAdd_ι _ (desc_compat g hg a) i,
      (H b).descAdd_ι _ (desc_compat g hg b) i, Hom.comm]

@[simp] theorem desc_comp (i) : (H.desc g hg).comp (ι i) = g i := by
  exact Hom.ext fun b x => (H b).descAdd_ι _ (desc_compat g hg b) i x

omit [IsDirectedOrder I] in
theorem ext (f g : L ⟶ₖ M) (h : ∀ i, f.comp (ι i) = g.comp (ι i)) :
    f = g := by
  apply Hom.ext
  intro b x
  obtain ⟨i, y, rfl⟩ := (H b).surj x
  exact congrArg (fun φ => φ.f b y) (h i)

end IsEColim

namespace IsHColim

theorem transfer_iff {Y : I → Cx} {M : Cx}
    {s : ∀ ⦃i j⦄, i ≤ j → (Y i ⟶ₖ Y j)} {t : ∀ i, Y i ⟶ₖ M}
    (f : ∀ i, X i ⟶ₖ Y i) (g : L ⟶ₖ M)
    (hs : ∀ {i j} (e : i ≤ j), (s e).comp (f i) = (f j).comp (step e))
    (ht : ∀ i, (t i).comp (f i) = g.comp (ι i))
    (hf : ∀ i, (f i).Qiso) (hg : g.Qiso) :
    IsHColim step ι ↔ IsHColim s t := by
  unfold IsHColim
  refine forall_congr' fun b => IsDirectLimit.transfer_iff
    (fun i => (f i).H b) (g.H b) ?_ ?_ (fun i => hf i b) (hg b)
  · intro i j e x
    simpa using congrArg (fun a => a.H b x) (hs e)
  · intro i x
    simpa using congrArg (fun a => a.H b x) (ht i)

theorem of_qiso [Nonempty I]
    (comm : ∀ {i j} (h : i ≤ j), (ι j).comp (step h) = ι i)
    (qiso : ∀ i, (ι i).Qiso) :
    IsHColim step ι := by
  intro b
  refine IsDirectLimit.of_bijective ?_ (fun i => qiso i b)
  intro i j h x
  simpa using congrArg (fun a => a.H b x) (comm h)

end IsHColim
end Cx
end OAI.NumberTheory.Transcendence
