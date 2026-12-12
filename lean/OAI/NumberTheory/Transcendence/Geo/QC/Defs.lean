module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Exact.Basic

/-!
# Quasi-coherence on ringed spaces

Definitions for the coherent cohomology library. A module is quasi-coherent
if it can locally be presented by generators and relations (arbitrary index
sets). We also define local finite type, finite presentation and the vector
bundle condition (finite locally free, not necessarily constant rank).

`GenOn`, `PresOn` and `FreeOn` describe generators, presentations and frames
on a set. They record index types, not cardinalities. Use them primarily on
**open** sets, where the meaning is standard.
`GenAt`, etc., mean the condition holds on some neighborhood; `FreeAt`
must not be confused with freeness at a single stalk.

We implement generators/relations by morphisms from free sheaves. The free
sheaf morphism API and more results about these notions are in subsequent files.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]

namespace RingSh

variable (R : RingSh (TopSite X)) (ι : Type*)

namespace Free

/-- Regularity for the free module on an index set. Besides coordinatewise
regularity we ask for a fixed finite bound on the supports locally. -/
def RegAt (x : X) (s : ∀ y, ι →₀ R y) : Prop :=
  (∀ i, R.RegAt x (fun y ↦ s y i)) ∧
    ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, (s y).support ⊆ I

lemma regAt_zero {x : X} : RegAt R ι x 0 :=
  ⟨fun _ ↦ R.regAt_zero x, ∅, by simp⟩

variable {R ι}

lemma RegAt.add {x : X} {s t : ∀ y, ι →₀ R y}
    (hs : RegAt R ι x s) (ht : RegAt R ι x t) :
    RegAt R ι x (s + t) := by
  classical
  obtain ⟨hs₁, I, hI⟩ := hs
  obtain ⟨ht₁, J, hJ⟩ := ht
  refine ⟨fun i ↦ (hs₁ i).add (ht₁ i), I ∪ J, ?_⟩
  filter_upwards [hI, hJ] with y hI' hJ'
    using Finsupp.support_add.trans (Finset.union_subset_union hI' hJ')

lemma regAt_single {x : X} {a : R.Raw} (ha : R.RegAt x a) (i : ι) :
    RegAt R ι x (fun y ↦ Finsupp.single i (a y)) := by
  classical
  refine ⟨fun j ↦ ?_, {i}, Eventually.of_forall fun _ ↦ Finsupp.support_single_subset⟩
  by_cases h : i = j
  · simpa [h]
  · simpa [Finsupp.single_apply, h] using! R.regAt_zero x

lemma RegAt.eventually_support {x : X} {s : ∀ y, ι →₀ R y} (hs : RegAt R ι x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support := by
  obtain ⟨hs, I, hI⟩ := hs
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, s x i = 0 → s y i = 0 :=
    (eventually_all_finset _).mpr fun i _ ↦ eventually_all.mpr fun e ↦
      (hs i).eventuallyEq (R.regAt_zero x) e
  filter_upwards [hI, h] with y hI' h'
  intro i hi
  exact Finsupp.mem_support_iff.mpr (mt (h' i (hI' hi)) (Finsupp.mem_support_iff.mp hi))

variable (R ι)

def germs : ModSh.GermData R (fun y ↦ ι →₀ R y) where
  RegAt := RegAt R ι
  zero := regAt_zero R ι
  add := RegAt.add
  neg := by
    rintro x s ⟨hs, I, hI⟩
    exact ⟨fun i ↦ (hs i).neg, I, by simpa using hI⟩
  smul := by
    rintro x a s ha ⟨hs, I, hI⟩
    exact ⟨fun i ↦ ha.smul (hs i), I, hI.mono fun _ h ↦ Finsupp.support_smul.trans h⟩
  congr := by
    rintro x s t ⟨hs, I, hI⟩ e
    exact ⟨fun i ↦ (hs i).congr (e.mono fun _ e' ↦ DFunLike.congr_fun e' i),
      I, (e.and hI).mono fun _ h ↦ h.1 ▸ h.2⟩
  eventually := by
    rintro x s ⟨hs, I, hI⟩
    have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, R.RegAt y (fun z ↦ s z i) :=
      (eventually_all_finset _).mpr fun i _ ↦ (hs i).eventually
    filter_upwards [eventually_eventually_nhds.mpr hI, h] with y hI' h'
    refine ⟨fun i ↦ ?_, I, hI'⟩
    by_cases hi : i ∈ I
    · exact h' i hi
    exact (R.regAt_zero y).congr (hI'.mono fun z hz ↦
      (Finsupp.notMem_support_iff.mp (mt (@hz i) hi)).symm)
  exists_regAt {x} v := by
    induction v using Finsupp.induction with
    | zero => exact ⟨_, regAt_zero R ι, rfl⟩
    | single_add i a v _ _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨b, hb, rfl⟩ := R.exists_regAt a
      exact ⟨_, (regAt_single hb i).add hs, rfl⟩
  local_eq {x s t} hs ht e := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ (s x).support, s y i = t y i :=
      (eventually_all_finset _).mpr fun i _ ↦
        (hs.1 i).eventuallyEq (ht.1 i) (DFunLike.congr_fun e i)
    filter_upwards [hs.eventually_support, ht.eventually_support, h] with y hs' ht' h'
    rw [← e] at ht'
    ext i
    by_cases hi : i ∈ (s x).support
    · exact h' i hi
    exact (Finsupp.notMem_support_iff.mp (mt (@hs' i) hi)).trans
      (Finsupp.notMem_support_iff.mp (mt (@ht' i) hi)).symm

end Free

/-- The free sheaf on the index set `ι`, with stalks modeled by `Finsupp`. -/
abbrev free : ModSh R :=
  -- Reducible stalk (so the Finsupp coercion, operations, etc., work smoothly).
  { (Free.germs R ι).modSh with
    stalk := fun x ↦ ι →₀ R x
    instAddCommGroup := fun _ ↦ inferInstance
    instModule := fun _ ↦ inferInstance }

variable {R ι}

lemma free_regAt_iff {x : X} {s : ∀ y, ι →₀ R y} :
    (R.free ι).RegAt x s ↔
      (∀ i, R.RegAt x (fun y ↦ s y i)) ∧
        ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, (s y).support ⊆ I :=
  (Free.germs R ι).regAt_modSh

end RingSh

namespace ModSh

variable {R : RingSh.{0,u} (TopSite X)} (M : ModSh.{0,u,v} R)

/-- Regularity of a morphism on a neighborhood of `x`. -/
def HomRegAt (N : ModSh R) (x : X) (f : ∀ y, M y →ₗ[R y] N y) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ ⦃s⦄, M.RegAt y s → N.RegAt y (fun z ↦ f z (s z))

/-- Generated on `U` with generator index set `ι`. -/
def GenOn (U : Set X) (ι : Type*) : Prop :=
  ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
    (R.free ι).HomRegOn M U g ∧
    ∀ y ∈ U, Surjective (g y)

/-- Presented on `U` with generators `ι` and relations `κ`. -/
def PresOn (U : Set X) (ι κ : Type*) : Prop :=
  ∃ (g : ∀ y, (ι →₀ R y) →ₗ[R y] M y)
    (f : ∀ y, (κ →₀ R y) →ₗ[R y] (ι →₀ R y)),
    (R.free ι).HomRegOn M U g ∧
    (R.free κ).HomRegOn (R.free ι) U f ∧
    (∀ y ∈ U, Surjective (g y)) ∧
    (∀ y ∈ U, Function.Exact (f y) (g y))

/-- Free on `U` with basis indexed by `ι`. -/
def FreeOn (U : Set X) (ι : Type*) : Prop :=
  ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
    (R.free ι).HomRegOn M U g ∧
    ∀ y ∈ U, Bijective (g y)

def GenAt (x : X) (ι : Type*) : Prop := ∃ U ∈ 𝓝 x, M.GenOn U ι

def PresAt (x : X) (ι κ : Type*) : Prop := ∃ U ∈ 𝓝 x, M.PresOn U ι κ

/-- Free on a neighborhood. -/
def FreeAt (x : X) (ι : Type*) : Prop := ∃ U ∈ 𝓝 x, M.FreeOn U ι

def QCAt (x : X) : Prop := ∃ ι κ : Type (max u v), M.PresAt x ι κ

def FTAt (x : X) : Prop := ∃ ι : Type, Finite ι ∧ M.GenAt x ι

def FPAt (x : X) : Prop := ∃ ι κ : Type, Finite ι ∧ Finite κ ∧ M.PresAt x ι κ

def VBAt (x : X) : Prop := ∃ ι : Type, Finite ι ∧ M.FreeAt x ι

/-- Quasi-coherent, i.e. locally presented. The bound on the index universes
imposes no restriction (see the resizing lemma). -/
def QC : Prop := ∀ x, M.QCAt x

/-- Of finite type (locally finitely generated). -/
def FT : Prop := ∀ x, M.FTAt x

/-- Of finite presentation. -/
def FP : Prop := ∀ x, M.FPAt x

/-- Vector bundle (finite locally free). -/
def VB : Prop := ∀ x, M.VBAt x

/-- The stalks on `U` are generated by global sections over `U`. -/
def GeneratedOn (U : Set X) : Prop :=
  ∀ x ∈ U, Submodule.span (R x) {m | ∃ s, M.RegOn U s ∧ s x = m} = ⊤

def Generated : Prop := M.GeneratedOn Set.univ

/-- Denominator-clearing condition for `t`. This will apply to regular `t`,
QC `M`, and `U` a qcqs open of a scheme. -/
structure Extends (U : Set X) (t : R.Raw) : Prop where
  kill {s} : M.RegOn U s → (∀ x ∈ U, IsUnit (t x) → s x = 0) →
    ∃ n : ℕ, ∀ x ∈ U, (t x) ^ n • s x = 0
  extend {s} : M.RegOn {x ∈ U | IsUnit (t x)} s →
    ∃ (n : ℕ) (r : M.Raw), M.RegOn U r ∧
      ∀ x ∈ U, IsUnit (t x) → r x = (t x) ^ n • s x

/-! ## Local morphism API -/

lemma homRegAt_id (x : X) : M.HomRegAt M x (fun _ ↦ .id) :=
  Eventually.of_forall fun _ _ hs ↦ hs

lemma homRegAt_zero (N : ModSh R) (x : X) : M.HomRegAt N x 0 :=
  Eventually.of_forall fun _ _ _ ↦ N.regAt_zero _

variable {M} {x : X} {U V : Set X}

section

variable {N P : ModSh R} {f g : ∀ y, M y →ₗ[R y] N y} {s : M.Raw} {a : R.Raw}

lemma Hom.homRegAt (f : M.Hom N) (x : X) : M.HomRegAt N x f :=
  Eventually.of_forall fun _ _ hs ↦ f.regAt hs

lemma HomRegOn.homRegAt (h : M.HomRegOn N U f) (hx : U ∈ 𝓝 x) :
    M.HomRegAt N x f :=
  mem_of_superset hx fun _ hy _ hs ↦ h hy hs

namespace HomRegAt

variable (hf : M.HomRegAt N x f)
include hf

lemma homRegOn : ∃ U ∈ 𝓝 x, M.HomRegOn N U f :=
  ⟨_, hf, fun _ hy ↦ hy⟩

lemma eventually : ∀ᶠ y in 𝓝 x, M.HomRegAt N y f :=
  eventually_eventually_nhds.mpr hf

lemma regAt (hs : M.RegAt x s) : N.RegAt x (fun y ↦ f y (s y)) :=
  hf.self_of_nhds hs

lemma add (hg : M.HomRegAt N x g) : M.HomRegAt N x (f + g) := by
  filter_upwards [hf, hg] with y h k s hs using (h hs).add (k hs)

lemma neg : M.HomRegAt N x (-f) :=
  hf.mono fun _ h _ hs ↦ (h hs).neg

lemma sub (hg : M.HomRegAt N x g) : M.HomRegAt N x (f - g) := by
  filter_upwards [hf, hg] with y h k s hs using (h hs).sub (k hs)

lemma smul (ha : R.RegAt x a) : M.HomRegAt N x (a • f) := by
  filter_upwards [hf, ha.eventually] with y h k s hs using k.smul (h hs)

lemma comp {g : ∀ y, P y →ₗ[R y] M y} (hg : P.HomRegAt M x g) :
    P.HomRegAt N x (fun y ↦ (f y).comp (g y)) := by
  filter_upwards [hf, hg] with y h k s hs using h (k hs)

lemma congr (e : ∀ᶠ y in 𝓝 x, f y = g y) : M.HomRegAt N x g := by
  filter_upwards [hf, eventually_eventually_nhds.mpr e] with y h e' s hs
  exact (h hs).congr (e'.mono fun _ h' ↦ DFunLike.congr_fun h' _)

lemma reflect (hi : ∀ᶠ y in 𝓝 x, Injective (f y)) (hs : N.RegAt x (fun y ↦ f y (s y))) :
    M.RegAt x s :=
  Sheets.regAt_reflect hf.self_of_nhds hi hs

end HomRegAt

lemma HomRegOn.of_comp_injective {g : ∀ y, P y →ₗ[R y] M y}
    (hf : M.HomRegOn N U f)
    (hi : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, Injective (f y))
    (hc : P.HomRegOn N U (fun y ↦ (f y).comp (g y))) :
    P.HomRegOn M U g :=
  fun _ hx _ hs ↦ hf.reflect hx (hi _ hx) (hc hx hs)

lemma HomRegAt.of_comp_injective {g : ∀ y, P y →ₗ[R y] M y}
    (hf : M.HomRegAt N x f)
    (hi : ∀ᶠ y in 𝓝 x, Injective (f y))
    (hc : P.HomRegAt N x (fun y ↦ (f y).comp (g y))) :
    P.HomRegAt M x g := by
  filter_upwards [hf.eventually, eventually_eventually_nhds.mpr hi, hc]
    with y h i k s hs using h.reflect i (k hs)

lemma HomRegOn.of_comp_surjective {g : ∀ y, N y →ₗ[R y] P y}
    (hf : M.HomRegOn N U f)
    (hs : ∀ x ∈ U, Surjective (f x))
    (hc : M.HomRegOn P U (fun y ↦ (g y).comp (f y))) :
    N.HomRegOn P U g := by
  intro x hx t ht
  obtain ⟨m, hm⟩ := hs x hx (t x)
  obtain ⟨s, hs', rfl⟩ := M.exists_regAt m
  exact (hc hx hs').congr (((hf hx hs').eventuallyEq ht hm).mono
    fun y hy ↦ congrArg (g y) hy)

lemma HomRegAt.of_comp_surjective {g : ∀ y, N y →ₗ[R y] P y}
    (hf : M.HomRegAt N x f)
    (hs : ∀ᶠ y in 𝓝 x, Surjective (f y))
    (hc : M.HomRegAt P x (fun y ↦ (g y).comp (f y))) :
    N.HomRegAt P x g := by
  obtain ⟨U, hU, hf'⟩ := hf.homRegOn
  obtain ⟨V, hV, hc'⟩ := hc.homRegOn
  refine HomRegOn.homRegAt ?_ (inter_mem (inter_mem hU hV) hs)
  exact (hf'.mono (fun _ h ↦ h.1.1)).of_comp_surjective (fun _ h ↦ h.2)
    (hc'.mono (fun _ h ↦ h.1.2))

lemma HomRegOn.exists_inverse (hf : M.HomRegOn N U f) (hU : IsOpen U)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    ∃ g : ∀ y, N y →ₗ[R y] M y, N.HomRegOn M U g ∧
      ∀ y ∈ U, LeftInverse (g y) (f y) ∧ RightInverse (g y) (f y) := by
  have h (y : X) (hy : y ∈ U) :
      ∃ g : N y →ₗ[R y] M y, LeftInverse g (f y) ∧ RightInverse g (f y) := by
    let e := LinearEquiv.ofBijective (f y) (hb y hy)
    exact ⟨e.symm.toLinearMap, e.left_inv, e.right_inv⟩
  choose! g hg using h
  refine ⟨g, hf.of_comp_surjective (fun y hy ↦ (hb y hy).2) ?_, hg⟩
  exact (M.homRegOn_id U).congr_of_isOpen hU fun y hy ↦
    LinearMap.ext fun _ ↦ ((hg y hy).1 _).symm

lemma HomRegAt.exists_inverse (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    ∃ g : ∀ y, N y →ₗ[R y] M y, N.HomRegAt M x g ∧
      ∀ᶠ y in 𝓝 x, LeftInverse (g y) (f y) ∧ RightInverse (g y) (f y) := by
  obtain ⟨U, hU, hf'⟩ := hf.homRegOn
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp (inter_mem hU hb)
  obtain ⟨g, hg, he⟩ := (hf'.mono fun y hy ↦ (hV hy).1).exists_inverse hVo
    fun y hy ↦ (hV hy).2
  exact ⟨g, hg.homRegAt (hVo.mem_nhds hx),
    mem_of_superset (hVo.mem_nhds hx) fun _ hy ↦ he _ hy⟩

end

/-! ## Basic locality lemmas -/

variable {ι κ : Type*}

lemma GenOn.mono (h : M.GenOn U ι) (h' : V ⊆ U) : M.GenOn V ι := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨g, hg.mono h', fun y hy ↦ hs y (h' hy)⟩

lemma PresOn.mono (h : M.PresOn U ι κ) (h' : V ⊆ U) : M.PresOn V ι κ := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  exact ⟨g, f, hg.mono h', hf.mono h', fun y hy ↦ hs y (h' hy), fun y hy ↦ he y (h' hy)⟩

lemma FreeOn.mono (h : M.FreeOn U ι) (h' : V ⊆ U) : M.FreeOn V ι := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, hg.mono h', fun y hy ↦ hb y (h' hy)⟩

lemma GeneratedOn.mono (h : M.GeneratedOn U) (h' : V ⊆ U) : M.GeneratedOn V := by
  intro x hx
  refine top_unique ((h x (h' hx)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨s, hs, e⟩
  exact ⟨s, hs.mono h', e⟩

lemma PresOn.genOn (h : M.PresOn U ι κ) : M.GenOn U ι := by
  obtain ⟨g, _, hg, _, hs, _⟩ := h
  exact ⟨g, hg, hs⟩

lemma FreeOn.genOn (h : M.FreeOn U ι) : M.GenOn U ι := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, hg, fun y hy ↦ (hb y hy).2⟩

lemma FreeOn.presOn (h : M.FreeOn U ι) (κ : Type*) : M.PresOn U ι κ := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, 0, hg, homRegOn_zero .., fun y hy ↦ (hb y hy).2,
    fun y hy ↦ (LinearMap.exact_zero_iff_injective ..).mpr (hb y hy).1⟩

lemma PresAt.genAt (h : M.PresAt x ι κ) : M.GenAt x ι := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.genOn⟩

lemma FreeAt.genAt (h : M.FreeAt x ι) : M.GenAt x ι := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.genOn⟩

lemma FreeAt.presAt (h : M.FreeAt x ι) (κ : Type*) : M.PresAt x ι κ := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.presOn κ⟩

lemma FPAt.ftAt (h : M.FPAt x) : M.FTAt x := by
  obtain ⟨ι, _, hι, _, h⟩ := h
  exact ⟨ι, hι, h.genAt⟩

lemma VBAt.fpAt (h : M.VBAt x) : M.FPAt x := by
  obtain ⟨ι, hι, h⟩ := h
  exact ⟨ι, ι, hι, hι, h.presAt ι⟩

lemma VBAt.ftAt (h : M.VBAt x) : M.FTAt x := h.fpAt.ftAt

lemma FP.ft (h : M.FP) : M.FT := fun x ↦ (h x).ftAt
lemma VB.fp (h : M.VB) : M.FP := fun x ↦ (h x).fpAt
lemma VB.ft (h : M.VB) : M.FT := h.fp.ft

lemma GenAt.eventually (h : M.GenAt x ι) : ∀ᶠ y in 𝓝 x, M.GenAt y ι := by
  obtain ⟨U, hx, hU⟩ := h
  exact (eventually_mem_nhds_iff.mpr hx).mono fun _ hy ↦ ⟨U, hy, hU⟩

lemma PresAt.eventually (h : M.PresAt x ι κ) : ∀ᶠ y in 𝓝 x, M.PresAt y ι κ := by
  obtain ⟨U, hx, hU⟩ := h
  exact (eventually_mem_nhds_iff.mpr hx).mono fun _ hy ↦ ⟨U, hy, hU⟩

lemma FreeAt.eventually (h : M.FreeAt x ι) : ∀ᶠ y in 𝓝 x, M.FreeAt y ι := by
  obtain ⟨U, hx, hU⟩ := h
  exact (eventually_mem_nhds_iff.mpr hx).mono fun _ hy ↦ ⟨U, hy, hU⟩

lemma QCAt.eventually (h : M.QCAt x) : ∀ᶠ y in 𝓝 x, M.QCAt y := by
  obtain ⟨ι, κ, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, κ, hy⟩

lemma FTAt.eventually (h : M.FTAt x) : ∀ᶠ y in 𝓝 x, M.FTAt y := by
  obtain ⟨ι, hι, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, hι, hy⟩

lemma FPAt.eventually (h : M.FPAt x) : ∀ᶠ y in 𝓝 x, M.FPAt y := by
  obtain ⟨ι, κ, hι, hκ, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, κ, hι, hκ, hy⟩

lemma VBAt.eventually (h : M.VBAt x) : ∀ᶠ y in 𝓝 x, M.VBAt y := by
  obtain ⟨ι, hι, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, hι, hy⟩

lemma genAt_iff :
    M.GenAt x ι ↔
      ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
        (R.free ι).HomRegAt M x g ∧ ∀ᶠ y in 𝓝 x, Surjective (g y) := by
  constructor
  · rintro ⟨U, hU, g, hg, hs⟩
    exact ⟨g, hg.homRegAt hU, mem_of_superset hU fun _ hy ↦ hs _ hy⟩
  · rintro ⟨g, hg, hs⟩
    obtain ⟨U, hU, hg'⟩ := hg.homRegOn
    exact ⟨_, inter_mem hU hs, g, hg'.mono Set.inter_subset_left, fun _ hy ↦ hy.2⟩

lemma freeAt_iff :
    M.FreeAt x ι ↔
      ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
        (R.free ι).HomRegAt M x g ∧ ∀ᶠ y in 𝓝 x, Bijective (g y) := by
  constructor
  · rintro ⟨U, hU, g, hg, hb⟩
    exact ⟨g, hg.homRegAt hU, mem_of_superset hU fun _ hy ↦ hb _ hy⟩
  · rintro ⟨g, hg, hb⟩
    obtain ⟨U, hU, hg'⟩ := hg.homRegOn
    exact ⟨_, inter_mem hU hb, g, hg'.mono Set.inter_subset_left, fun _ hy ↦ hy.2⟩

lemma presAt_iff :
    M.PresAt x ι κ ↔
      ∃ (g : ∀ y, (ι →₀ R y) →ₗ[R y] M y)
        (f : ∀ y, (κ →₀ R y) →ₗ[R y] (ι →₀ R y)),
        (R.free ι).HomRegAt M x g ∧
        (R.free κ).HomRegAt (R.free ι) x f ∧
        (∀ᶠ y in 𝓝 x, Surjective (g y)) ∧
        (∀ᶠ y in 𝓝 x, Function.Exact (f y) (g y)) := by
  constructor
  · rintro ⟨U, hU, g, f, hg, hf, hs, he⟩
    exact ⟨g, f, hg.homRegAt hU, hf.homRegAt hU,
      mem_of_superset hU fun _ hy ↦ hs _ hy,
      mem_of_superset hU fun _ hy ↦ he _ hy⟩
  · rintro ⟨g, f, hg, hf, hs, he⟩
    obtain ⟨U, hU, hg'⟩ := hg.homRegOn
    obtain ⟨V, hV, hf'⟩ := hf.homRegOn
    exact ⟨_, inter_mem (inter_mem hU hV) (inter_mem hs he), g, f,
      hg'.mono (fun _ h ↦ h.1.1), hf'.mono (fun _ h ↦ h.1.2),
      fun _ h ↦ h.2.1, fun _ h ↦ h.2.2⟩

end ModSh
end OAI.NumberTheory.Transcendence
