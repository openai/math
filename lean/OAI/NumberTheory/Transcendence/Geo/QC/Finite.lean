module

public import OAI.NumberTheory.Transcendence.Geo.QC.Free
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Compactness.Compact

/-!
# Finiteness properties on ringed spaces

This file records stalk consequences of finite type / finite presentation /
vector bundle hypotheses and criteria for propagating facts at one stalk to a
neighborhood. It also shows how to extract finitely many generators over a
compact set. Finally we show that pullback preserves presentations, hence
quasi-coherence and the finiteness properties.

Highlights:
* `FTAt.eventually_surjective`, `FPAt.eventually_bijective`
* `FPAt.exists_homRegAt`: spreading a map from the stalk
* `FPAt.vbAt_of_free`
* `RingSh.freeSec`, `FreeOn.isBC_germ`: sections on compact opens
* `IsPullOn`: local realization of a pullback; preservation properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh (TopSite X)} {M N P : ModSh R}
variable {x : X} {U : Set X} {ι κ : Type*}

namespace ModSh

open OAI.NumberTheory.Transcendence.QC

/-! ## Stalks -/

lemma FTAt.finite (h : M.FTAt x) : Module.Finite (R x) (M x) := by
  obtain ⟨ι, _, h⟩ := h
  obtain ⟨g, _, hs⟩ := genAt_iff.mp h
  exact .of_surjective (g x) hs.self_of_nhds

lemma FPAt.finitePresentation (h : M.FPAt x) :
    Module.FinitePresentation (R x) (M x) := by
  obtain ⟨ι, κ, _, _, h⟩ := h
  obtain ⟨g, f, _, _, hs, he⟩ := presAt_iff.mp h
  refine Module.finitePresentation_of_free_of_surjective (g x) hs.self_of_nhds ?_
  rw [he.self_of_nhds.linearMap_ker_eq]
  exact Submodule.fg_range (f x)

lemma FreeAt.exists_basis (h : M.FreeAt x ι) : Nonempty (Module.Basis ι (R x) (M x)) := by
  obtain ⟨g, _, hb⟩ := freeAt_iff.mp h
  exact ⟨.ofRepr (LinearEquiv.ofBijective (g x) hb.self_of_nhds).symm⟩

lemma FreeAt.free (h : M.FreeAt x ι) : Module.Free (R x) (M x) := by
  obtain ⟨b⟩ := h.exists_basis
  exact .of_basis b

lemma VBAt.free (h : M.VBAt x) : Module.Free (R x) (M x) := by
  obtain ⟨_, _, h⟩ := h
  exact h.free

lemma VBAt.finite (h : M.VBAt x) : Module.Finite (R x) (M x) := h.ftAt.finite

/-! ## Propagation under finite type -/

/-- If enough sections land locally in `P`, to generate at the single point `x`,
then `P` is the whole module near `x`. -/
lemma FTAt.eventually_top (h : M.FTAt x)
    (P : ∀ y, Submodule (R y) (M y)) {S : Set (M x)}
    (hS : Submodule.span (R x) S = ⊤)
    (hp : ∀ m ∈ S, ∃ s, M.RegAt x s ∧ s x = m ∧ ∀ᶠ y in 𝓝 x, s y ∈ P y) :
    ∀ᶠ y in 𝓝 x, P y = ⊤ := by
  have H (s : M.Raw) (hs : M.RegAt x s) : ∀ᶠ y in 𝓝 x, s y ∈ P y := by
    refine regAt_span_induction (fun t ↦ ∀ᶠ y in 𝓝 x, t y ∈ P y) hs
      (hS.ge Submodule.mem_top) hp ?_
      (Eventually.of_forall fun _ ↦ Submodule.zero_mem _) ?_ ?_
    · intro _ _ _ e h'
      exact (e.and h').mono fun _ he ↦ he.1 ▸ he.2
    · intro _ _ _ _ h' h''
      exact (h'.and h'').mono fun y hy ↦ (P y).add_mem hy.1 hy.2
    · intro _ _ _ _ h'
      exact h'.mono fun y hy ↦ (P y).smul_mem _ hy
  obtain ⟨ι, _, U, hU, hg⟩ := h
  obtain ⟨s, hs, he⟩ := genOn_iff_span.mp hg
  have hP : ∀ᶠ y in 𝓝 x, ∀ i, s i y ∈ P y :=
    eventually_all.mpr fun i ↦ H _ (hs i (mem_of_mem_nhds hU))
  filter_upwards [hU, hP] with y hy hy'
  refine top_unique ((he y hy).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  exact hy' i

lemma FTAt.eventually_top_of_forall (h : M.FTAt x)
    (P : ∀ y, Submodule (R y) (M y))
    (hp : ∀ m, ∃ s, M.RegAt x s ∧ s x = m ∧ ∀ᶠ y in 𝓝 x, s y ∈ P y) :
    ∀ᶠ y in 𝓝 x, P y = ⊤ :=
  h.eventually_top P Submodule.span_univ (fun m _ ↦ hp m)

lemma FTAt.eventually_span (h : M.FTAt x) {s : ι → M.Raw}
    (hs : ∀ i, M.RegAt x (s i))
    (hg : Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤) :
    ∀ᶠ y in 𝓝 x, Submodule.span (R y) (Set.range (fun i ↦ s i y)) = ⊤ := by
  refine h.eventually_top _ hg ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hs i, rfl, Eventually.of_forall fun _ ↦ Submodule.subset_span ⟨i, rfl⟩⟩

lemma FTAt.eventually_surjective (h : N.FTAt x) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegAt N x f) (hs : Surjective (f x)) :
    ∀ᶠ y in 𝓝 x, Surjective (f y) := by
  simp_rw [← LinearMap.range_eq_top]
  refine h.eventually_top_of_forall _ fun m ↦ ?_
  obtain ⟨a, rfl⟩ := hs m
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt a
  exact ⟨_, hf.regAt hs, rfl, Eventually.of_forall fun y ↦ ⟨s y, rfl⟩⟩

lemma FTAt.eventually_zero (h : M.FTAt x) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegAt N x f) (hz : f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 := by
  simp_rw [← LinearMap.ker_eq_top]
  refine h.eventually_top_of_forall _ fun m ↦ ?_
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt m
  exact ⟨_, hs, rfl, (hf.regAt hs).eventuallyEq (N.regAt_zero x)
    (DFunLike.congr_fun hz _)⟩

lemma FTAt.eventually_eq (h : M.FTAt x) {f g : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegAt N x f) (hg : M.HomRegAt N x g) (e : f x = g x) :
    ∀ᶠ y in 𝓝 x, f y = g y :=
  (h.eventually_zero (hf.sub hg) (sub_eq_zero.mpr e)).mono fun _ hy ↦ sub_eq_zero.mp hy

lemma FTAt.eventually_subsingleton (h : M.FTAt x) (ht : Subsingleton (M x)) :
    ∀ᶠ y in 𝓝 x, Subsingleton (M y) := by
  filter_upwards [h.eventually_zero (M.homRegAt_id x) (Subsingleton.elim ..)] with y hy
  have (m : M y) : m = 0 := DFunLike.congr_fun hy m
  exact ⟨fun a b ↦ (this a).trans (this b).symm⟩

/-- For finite type source, regularity of a morphism may be tested at a
single point. -/
lemma FTAt.homRegAt (h : M.FTAt x) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : ∀ s, M.RegAt x s → N.RegAt x (fun y ↦ f y (s y))) :
    M.HomRegAt N x f := by
  obtain ⟨ι, _, hg⟩ := h
  obtain ⟨g, hg, hs⟩ := genAt_iff.mp hg
  exact hg.of_comp_surjective hs
    (homRegAt_from_free_iff.mpr fun i ↦ hf _ (hg.column i))

/-! ## Finite generators -/

lemma FTAt.eventually_span_finset (h : M.FTAt x) {s : ι → M.Raw}
    (hs : ∀ i, M.RegAt x (s i))
    (hg : Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤) :
    ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, Submodule.span (R y) ((fun i ↦ s i y) '' I) = ⊤ := by
  classical
  have hf : (Submodule.span (R x) (Set.range (fun i ↦ s i x))).FG := by
    rw [hg]
    exact h.finite.fg_top
  obtain ⟨J, hJ, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  rw [← Set.image_univ] at hJ
  obtain ⟨I, _, rfl⟩ := Finset.subset_set_image_iff.mp hJ
  rw [Finset.coe_image, Set.image_eq_range, hg] at e
  refine ⟨I, ?_⟩
  simp_rw [Set.image_eq_range]
  exact h.eventually_span (fun i : I ↦ hs i) e.symm

lemma exists_finset_span (hU : IsCompact U) (h : ∀ x ∈ U, M.FTAt x) {s : ι → M.Raw}
    (hs : ∀ i, M.RegOn U (s i))
    (hg : ∀ x ∈ U, Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤) :
    ∃ I : Finset ι, ∀ x ∈ U, Submodule.span (R x) ((fun i ↦ s i x) '' I) = ⊤ := by
  let V (I : Finset ι) := interior {x | Submodule.span (R x) ((fun i ↦ s i x) '' I) = ⊤}
  have hm : Monotone V := fun _ _ e ↦ interior_mono fun x hx ↦
    top_unique ((show _ = ⊤ from hx).ge.trans (Submodule.span_mono
      (Set.image_mono (Finset.coe_subset.mpr e))))
  have hc : U ⊆ ⋃ I, V I := by
    intro x hx
    obtain ⟨I, hI⟩ := (h x hx).eventually_span_finset (fun i ↦ hs i hx) (hg x hx)
    exact Set.mem_iUnion.mpr ⟨I, mem_interior_iff_mem_nhds.mpr hI⟩
  obtain ⟨I, hI⟩ := hU.elim_directed_cover V (fun _ ↦ isOpen_interior) hc hm.directed_le
  exact ⟨I, fun _ hx ↦ by
    have h' := interior_subset (hI hx)
    exact h'⟩

lemma GeneratedOn.finite_genOn (hg : M.GeneratedOn U)
    (hU : IsCompact U) (h : ∀ x ∈ U, M.FTAt x) :
    ∃ n, M.GenOn U (Fin n) := by
  obtain ⟨s, hs, hs'⟩ := genOn_iff_span.mp hg.genOn
  obtain ⟨I, hI⟩ := exists_finset_span hU h hs hs'
  have : M.GenOn U I := by
    simp_rw [Set.image_eq_range] at hI
    exact genOn_iff_span.mpr ⟨fun i ↦ s i, fun i ↦ hs i, hI⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact ⟨n, this.reindex e⟩

end ModSh

/-! ## Descending and lifting maps -/

lemma QC.exists_desc_of_ker_le {A B D E F : Type*} [Ring A] [Ring B]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    [Module A D] [Module A E] [Module B F] {σ : A →+* B}
    {p : D →ₗ[A] E} {f : D →ₛₗ[σ] F}
    (hp : Surjective p) (h : LinearMap.ker p ≤ LinearMap.ker f) :
    ∃ g : E →ₛₗ[σ] F, g.comp p = f := by
  refine ⟨((LinearMap.ker p).liftQ f h).comp
    (p.quotKerEquivOfSurjective hp).symm.toLinearMap, LinearMap.ext fun x ↦ ?_⟩
  simp

namespace ModSh

open OAI.NumberTheory.Transcendence.QC

lemma HomRegAt.exists_desc {p : ∀ y, M y →ₗ[R y] N y} (hp : M.HomRegAt N x p)
    (hs : ∀ᶠ y in 𝓝 x, Surjective (p y))
    {f : ∀ y, M y →ₗ[R y] P y} (hf : M.HomRegAt P x f)
    (hk : ∀ᶠ y in 𝓝 x, LinearMap.ker (p y) ≤ LinearMap.ker (f y)) :
    ∃ g, N.HomRegAt P x g ∧ ∀ᶠ y in 𝓝 x, (g y).comp (p y) = f y := by
  obtain ⟨U, hU, h⟩ := eventually_iff_exists_mem.mp (hs.and hk)
  choose! g hg using fun y hy ↦ exists_desc_of_ker_le (h y hy).1 (h y hy).2
  have he : ∀ᶠ y in 𝓝 x, (g y).comp (p y) = f y :=
    mem_of_superset hU fun y hy ↦ hg y hy
  exact ⟨g, hp.of_comp_surjective hs (hf.congr (he.mono fun _ e ↦ e.symm)), he⟩

lemma exists_homRegAt_free [Finite ι] (f : (ι →₀ R x) →ₗ[R x] M x) :
    ∃ g, (R.free ι).HomRegAt M x g ∧ g x = f := by
  choose s hs he using fun i ↦ M.exists_regAt (f (Finsupp.single i 1))
  refine ⟨fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ s i y),
    homRegAt_linearCombination hs, free_ext fun i ↦ ?_⟩
  simpa using he i

lemma FPAt.exists_homRegAt (h : M.FPAt x) (f : M x →ₗ[R x] N x) :
    ∃ g, M.HomRegAt N x g ∧ g x = f := by
  obtain ⟨ι, κ, _, _, h⟩ := h
  obtain ⟨p, r, hp, hr, hs, he⟩ := presAt_iff.mp h
  obtain ⟨u, hu, eu⟩ := exists_homRegAt_free (f.comp (p x))
  have hz := ((R.vb_free κ).ft x).eventually_zero (hu.comp hr) (by
    rw [eu, LinearMap.comp_assoc, he.self_of_nhds.linearMap_comp_eq_zero, LinearMap.comp_zero])
  have hk : ∀ᶠ y in 𝓝 x, LinearMap.ker (p y) ≤ LinearMap.ker (u y) := by
    filter_upwards [he, hz] with y he' hz'
    rw [he'.linearMap_ker_eq]
    exact LinearMap.range_le_ker_iff.mpr hz'
  obtain ⟨g, hg, eg⟩ := hp.exists_desc hs hu hk
  exact ⟨g, hg, (LinearMap.cancel_right hs.self_of_nhds).mp (eg.self_of_nhds.trans eu)⟩

lemma FPAt.eventually_bijective (hN : N.FPAt x) (hM : M.FTAt x)
    {f : ∀ y, M y →ₗ[R y] N y} (hf : M.HomRegAt N x f) (hb : Bijective (f x)) :
    ∀ᶠ y in 𝓝 x, Bijective (f y) := by
  let e := LinearEquiv.ofBijective (f x) hb
  obtain ⟨g, hg, he⟩ := hN.exists_homRegAt e.symm.toLinearMap
  have hl := hM.eventually_eq (hg.comp hf) (M.homRegAt_id x)
    (by rw [he]; exact LinearMap.ext e.left_inv)
  filter_upwards [hl, hN.ftAt.eventually_surjective hf hb.2] with y hl' hs
  exact ⟨LeftInverse.injective (g := g y) (DFunLike.congr_fun hl'), hs⟩

/-! ## Bases -/

end ModSh

namespace QC

lemma free_bijective_iff {A D : Type*} [Semiring A] [AddCommMonoid D] [Module A D]
    (f : (ι →₀ A) →ₗ[A] D) :
    Bijective f ↔ ∃ b : Module.Basis ι A D, ∀ i, b i = f (Finsupp.single i 1) := by
  constructor
  · intro h
    exact ⟨.ofRepr (LinearEquiv.ofBijective f h).symm, fun _ ↦ rfl⟩
  · rintro ⟨b, hb⟩
    have e : f = b.repr.symm.toLinearMap := free_ext fun i ↦ (hb i).symm
    rw [e]
    exact b.repr.symm.bijective

lemma linearCombination_bijective_iff {A D : Type*} [Semiring A] [AddCommMonoid D]
    [Module A D] (s : ι → D) :
    Bijective (Finsupp.linearCombination A s) ↔
      ∃ b : Module.Basis ι A D, ∀ i, b i = s i := by
  simp [free_bijective_iff]

end QC

namespace ModSh

open OAI.NumberTheory.Transcendence.QC

lemma freeOn_iff_basis :
    M.FreeOn U ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegOn U (s i)) ∧
      ∀ x ∈ U, ∃ b : Module.Basis ι (R x) (M x), ∀ i, b i = s i x := by
  constructor
  · rintro ⟨g, hg, hb⟩
    exact ⟨_, hg.column, fun x hx ↦ (free_bijective_iff _).mp (hb x hx)⟩
  · rintro ⟨s, hs, hb⟩
    exact ⟨fun x ↦ Finsupp.linearCombination (R x) (fun i ↦ s i x),
      homRegOn_linearCombination hs, fun x hx ↦
        (linearCombination_bijective_iff _).mpr (hb x hx)⟩

lemma freeAt_iff_basis [Finite ι] :
    M.FreeAt x ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegAt x (s i)) ∧
      ∀ᶠ y in 𝓝 x, ∃ b : Module.Basis ι (R y) (M y), ∀ i, b i = s i y := by
  rw [freeAt_iff]
  constructor
  · rintro ⟨g, hg, hb⟩
    exact ⟨_, hg.column, hb.mono fun _ ↦ (free_bijective_iff _).mp⟩
  · rintro ⟨s, hs, hb⟩
    exact ⟨fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ s i y),
      homRegAt_linearCombination hs, hb.mono fun _ ↦ (linearCombination_bijective_iff _).mpr⟩

lemma FPAt.eventually_basis [Finite ι] (h : M.FPAt x) {s : ι → M.Raw}
    (hs : ∀ i, M.RegAt x (s i)) (b : Module.Basis ι (R x) (M x)) (hb : ∀ i, b i = s i x) :
    ∀ᶠ y in 𝓝 x, ∃ b : Module.Basis ι (R y) (M y), ∀ i, b i = s i y := by
  simp_rw [← linearCombination_bijective_iff]
  exact h.eventually_bijective ((R.vb_free ι).ft x) (homRegAt_linearCombination hs)
    ((linearCombination_bijective_iff _).mpr ⟨b, hb⟩)

lemma FPAt.freeAt [Finite ι] (h : M.FPAt x) (b : Module.Basis ι (R x) (M x)) :
    M.FreeAt x ι := by
  choose s hs hb using fun i ↦ M.exists_regAt (b i)
  exact freeAt_iff_basis.mpr ⟨s, hs, h.eventually_basis hs b (fun i ↦ (hb i).symm)⟩

lemma FPAt.vbAt_of_free (h : M.FPAt x) (hf : Module.Free (R x) (M x)) :
    M.VBAt x := by
  have := h.ftAt.finite
  exact (h.freeAt (Module.Free.chooseBasis (R x) (M x))).vbAt

lemma FPAt.vbAt_of_flat [IsLocalRing (R x)] (h : M.FPAt x)
    (hf : Module.Flat (R x) (M x)) : M.VBAt x := by
  have := h.ftAt.finite
  exact h.vbAt_of_free Module.free_of_flat_of_isLocalRing

end ModSh

/-! ## Sections of a free sheaf -/

namespace RingSh

/-- A section on a compact set has uniformly finite support. -/
lemma free_support_finite (hU : IsCompact U) {s : (R.free ι).Raw}
    (hs : (R.free ι).RegOn U s) :
    ∃ I : Finset ι, ∀ x ∈ U, (s x).support ⊆ I := by
  classical
  obtain ⟨T, _, hT⟩ := hU.elim_nhds_subcover
    (fun x ↦ {y | (s y).support ⊆ (s x).support})
    (fun _ hx ↦ free_eventually_support (hs hx))
  refine ⟨T.biUnion fun x ↦ (s x).support, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.mp (hT hx)
  exact fun i hi ↦ Finset.mem_biUnion.mpr ⟨y, hy, e hi⟩

variable (R ι)

/-- Canonical map from the free module on sections to sections of the
free sheaf. -/
def freeSec (V : Opens X) :
    (ι →₀ R.Sec V) →ₗ[R.Sec V] (R.free ι).Sec V :=
  Finsupp.linearCombination (R.Sec V) fun i ↦ (R.free_regOn_single_one V i).sec

variable {R ι} {V : Opens X}

lemma freeSec_app (v : ι →₀ R.Sec V) (x : X) (hx) (i : ι) :
    R.freeSec ι V v x hx i = v i x hx := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add j a v _ _ ih =>
    have hj : R.freeSec ι V (Finsupp.single j a) x hx i = Finsupp.single j a i x hx := by
      by_cases h : j = i <;> simp [freeSec, h]
    simp [hj, ih]

variable (R ι)

lemma injective_freeSec (V : Opens X) : Injective (R.freeSec ι V) := by
  intro v w e
  ext i x hx
  rw [← freeSec_app v, ← freeSec_app w, e]

lemma bijective_freeSec (hV : IsCompact (V : Set X) ∨ Finite ι) :
    Bijective (R.freeSec ι V) := by
  refine ⟨R.injective_freeSec ι V, fun s ↦ ?_⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset ι, ∀ x ∈ V, (s.extend x).support ⊆ I := by
    rcases hV with hV | hι
    · exact free_support_finite hV s.regOn_extend
    · let := Fintype.ofFinite ι
      exact ⟨Finset.univ, fun _ _ ↦ Finset.subset_univ _⟩
  let c (i : ι) : R.Sec V := (ModSh.homRegOn_lapply i).sec s
  have hc (i : ι) : c i ≠ 0 → i ∈ I := by
    contrapose!
    intro hi
    ext x hx
    have hx' := hI x hx.down
    rw [s.extend_of_mem hx.down] at hx'
    exact Finsupp.notMem_support_iff.mp (mt (@hx' i) hi)
  refine ⟨Finsupp.onFinset I c hc, ?_⟩
  ext x hx i
  rw [freeSec_app]
  rfl

variable {R ι}

lemma freeSec_apply (v : ι →₀ R.Sec V) (x : X) (hx) :
    R.freeSec ι V v x hx = Finsupp.mapRange (R.germ V x hx) (map_zero _) v :=
  Finsupp.ext (freeSec_app v x hx)

end RingSh

namespace ModSh

variable {V : Opens X}

lemma HomRegOn.injective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hi : ∀ x ∈ V, Injective (f x)) :
    Injective hf.sec := by
  intro s t e
  ext x hx
  exact hi x hx.down (congrArg (fun v : N.Sec V ↦ v x hx) e)

lemma HomRegOn.bijective_sec {f : ∀ x, M x →ₗ[R x] N x}
    (hf : M.HomRegOn N V f) (hb : ∀ x ∈ V, Bijective (f x)) :
    Bijective hf.sec := by
  obtain ⟨g, hg, he⟩ := hf.exists_inverse V.isOpen hb
  refine ⟨hf.injective_sec (fun x hx ↦ (hb x hx).1), fun t ↦ ⟨hg.sec t, ?_⟩⟩
  ext x hx
  exact (he x hx.down).2 _

lemma FreeOn.exists_basis_sec (h : M.FreeOn V ι) (hV : IsCompact (V : Set X) ∨ Finite ι) :
    Nonempty (Module.Basis ι (R.Sec V) (M.Sec V)) := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨.ofRepr (LinearEquiv.ofBijective (hf.sec.comp (R.freeSec ι V))
    ((hf.bijective_sec hb).comp (R.bijective_freeSec ι hV))).symm⟩

lemma FreeOn.isBC_germ (h : M.FreeOn V ι) (hV : IsCompact (V : Set X) ∨ Finite ι)
    (hx : (TopSite X).ptOver V x) :
    IsBC (R.germ V x hx) (M.germ V x hx) := by
  obtain ⟨f, hf, hb⟩ := h
  have hl := IsBC.of_bijective (hf.sec.comp (R.freeSec ι V)) surjective_id
    ((hf.bijective_sec hb).comp (R.bijective_freeSec ι hV))
  have hr := IsBC.of_bijective (f x) surjective_id (hb x hx.down)
  apply hl.of_comp
  exact (hr.comp (IsBC.finsupp (R.germ V x hx) ι)).congr (by simp) fun v ↦
    congrArg (f x) (R.freeSec_apply v x hx).symm

end ModSh

/-! ## Pullback -/

namespace QC

variable {A B D E : Type*} [CommRing A] [CommRing B]
variable [AddCommGroup D] [AddCommGroup E] [Module A D] [Module B E]

/-- Apply a coefficient map to the columns of a matrix. We only need the
map to be semilinear on the set of interest; hence the function interface. -/
def mapFree (B : Type*) [CommRing B] [Module B E] (i : D → E) (g : (ι →₀ A) →ₗ[A] D) :
    (ι →₀ B) →ₗ[B] E :=
  Finsupp.linearCombination B fun j ↦ i (g (Finsupp.single j 1))

@[simp] lemma mapFree_single (i : D → E) (g : (ι →₀ A) →ₗ[A] D) (j : ι) :
    mapFree B i g (Finsupp.single j 1) = i (g (Finsupp.single j 1)) := by
  simp [mapFree]

variable {σ : A →+* B} {i : D → E}

lemma mapFree_comm (hi : IsBC σ i) (g : (ι →₀ A) →ₗ[A] D) (v : ι →₀ A) :
    mapFree B i g (Finsupp.mapRange σ (map_zero σ) v) = i (g v) := by
  have e : (mapFree B i g).comp (IsBC.finsupp σ ι).linearMap = hi.linearMap.comp g :=
    free_ext fun _ ↦ by simp
  exact DFunLike.congr_fun e v

lemma mapFree_surjective (hi : IsBC σ i) {g : (ι →₀ A) →ₗ[A] D} (hg : Surjective g) :
    Surjective (mapFree B i g) :=
  hi.map_surjective g _ (mapFree_comm hi g) hg

lemma exact_mapFree (hi : IsBC σ i) {g : (ι →₀ A) →ₗ[A] D}
    {f : (κ →₀ A) →ₗ[A] (ι →₀ A)} (hg : Surjective g) (he : Exact f g) :
    Exact (mapFree B (Finsupp.mapRange σ (map_zero σ)) f) (mapFree B i g) :=
  IsBC.map_exact_or f g _ _ (.finsupp ..) (.finsupp ..) hi
    (mapFree_comm (.finsupp ..) f) (mapFree_comm hi g) he (.inl hg)

end QC

namespace ModSh

variable {Y : Type} [TopologicalSpace Y] {S : RingSh (TopSite Y)}

/-- A realization on `W` of a pullback of `M`. This pointwise interface lets us
also handle maps of ringed spaces defined on open subsets only (in particular
a ring hom on stalks needn't extend as a ring hom). As for `HomRegOn`, use
mainly on *open* `W`. -/
structure IsPullOn (M : ModSh R) (L : ModSh S)
    (W : Set Y) (f : Y → X)
    (σ : ∀ y, R (f y) → S y) (i : ∀ y, M (f y) → L y) : Prop where
  continuousAt : ∀ y ∈ W, ContinuousAt f y
  map_zero : ∀ y, σ y 0 = 0
  regAt_ring {y} : y ∈ W → ∀ ⦃s⦄, R.RegAt (f y) s →
    S.RegAt y (fun z ↦ σ z (s (f z)))
  regAt {y} : y ∈ W → ∀ ⦃s⦄, M.RegAt (f y) s →
    L.RegAt y (fun z ↦ i z (s (f z)))
  bc : ∀ y ∈ W, ∃ φ : R (f y) →+* S y, ⇑φ = σ y ∧ IsBC φ (i y)

namespace IsPullOn

open OAI.NumberTheory.Transcendence.QC

variable {L : ModSh S} {W : Set Y} {f : Y → X}
  {σ : ∀ y, R (f y) → S y} {i : ∀ y, M (f y) → L y}
  (h : IsPullOn M L W f σ i)

include h

lemma mono {W' : Set Y} (he : W' ⊆ W) : IsPullOn M L W' f σ i where
  continuousAt _ hy := h.continuousAt _ (he hy)
  map_zero := h.map_zero
  regAt_ring hy _ hs := h.regAt_ring (he hy) hs
  regAt hy _ hs := h.regAt (he hy) hs
  bc _ hy := h.bc _ (he hy)

private lemma free_eq (ι : Type*) (y : Y) {φ : R (f y) →+* S y}
    (e : ⇑φ = σ y) :
    Finsupp.mapRange (α := ι) (σ y) (h.map_zero y) =
      Finsupp.mapRange φ (_root_.map_zero φ) := by
  ext v j
  exact congrFun e.symm _

lemma free (ι : Type*) :
    IsPullOn (R.free ι) (S.free ι) W f σ
      (fun y ↦ Finsupp.mapRange (σ y) (h.map_zero y)) where
  continuousAt := h.continuousAt
  map_zero := h.map_zero
  regAt_ring hy _ hs := h.regAt_ring hy hs
  regAt {y} hy s hs := by
    obtain ⟨h₁, I, hI⟩ := RingSh.free_regAt_iff.mp hs
    exact RingSh.free_regAt_iff.mpr ⟨fun j ↦ h.regAt_ring hy (h₁ j),
      I, ((h.continuousAt y hy).eventually hI).mono fun _ hk ↦
        Finsupp.support_mapRange.trans hk⟩
  bc y hy := by
    obtain ⟨φ, e, _⟩ := h.bc y hy
    exact ⟨φ, e, (IsBC.finsupp φ ι).congr rfl (congrFun (h.free_eq ι y e).symm)⟩

variable {y : Y}

lemma regOn (hf : Set.MapsTo f W U) {s : M.Raw} (hs : M.RegOn U s) :
    L.RegOn W (fun y ↦ i y (s (f y))) :=
  fun _ hy ↦ h.regAt hy (hs (hf hy))

lemma homRegOn_mapFree (hf : Set.MapsTo f W U)
    {g : ∀ x, (ι →₀ R x) →ₗ[R x] M x}
    (hg : (R.free ι).HomRegOn M U g) :
    (S.free ι).HomRegOn L W (fun y ↦ mapFree (S y) (i y) (g (f y))) :=
  homRegOn_linearCombination fun j ↦ h.regOn hf (hg.column j)

lemma genOn (hf : Set.MapsTo f W U) (hm : M.GenOn U ι) :
    L.GenOn W ι := by
  obtain ⟨g, hg, hs⟩ := hm
  refine ⟨_, h.homRegOn_mapFree hf hg, fun y hy ↦ ?_⟩
  obtain ⟨_, _, hb⟩ := h.bc y hy
  exact mapFree_surjective hb (hs _ (hf hy))

lemma generatedOn (hf : Set.MapsTo f W U) (hm : M.GeneratedOn U) :
    L.GeneratedOn W :=
  (h.genOn hf hm.genOn).generatedOn

lemma presOn (hf : Set.MapsTo f W U) (hm : M.PresOn U ι κ) :
    L.PresOn W ι κ := by
  obtain ⟨g, r, hg, hr, hs, he⟩ := hm
  refine ⟨_, _, h.homRegOn_mapFree hf hg, (h.free ι).homRegOn_mapFree hf hr,
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨_, _, hb⟩ := h.bc y hy
    exact mapFree_surjective hb (hs _ (hf hy))
  · obtain ⟨_, hφ, hb⟩ := h.bc y hy
    rw [h.free_eq ι y hφ]
    exact exact_mapFree hb (hs _ (hf hy)) (he _ (hf hy))

lemma freeOn (hf : Set.MapsTo f W U) (hm : M.FreeOn U ι) :
    L.FreeOn W ι := by
  obtain ⟨s, hs, hb⟩ := freeOn_iff_basis.mp hm
  refine freeOn_iff_basis.mpr ⟨_, fun j ↦ h.regOn hf (hs j), fun y hy ↦ ?_⟩
  obtain ⟨_, _, hbc⟩ := h.bc y hy
  obtain ⟨b, e⟩ := hb _ (hf hy)
  exact ⟨hbc.basis b, fun j ↦ by rw [IsBC.basis_apply, e]⟩

lemma genAt (hy : W ∈ 𝓝 y) (hm : M.GenAt (f y) ι) :
    L.GenAt y ι := by
  obtain ⟨U, hU, hm'⟩ := hm
  exact ⟨W ∩ f ⁻¹' U, inter_mem hy (h.continuousAt y (mem_of_mem_nhds hy) hU),
    (h.mono Set.inter_subset_left).genOn (fun _ h ↦ h.2) hm'⟩

lemma ftAt (hy : W ∈ 𝓝 y) (hm : M.FTAt (f y)) :
    L.FTAt y := by
  obtain ⟨ι, _, hm'⟩ := hm
  exact (h.genAt hy hm').ftAt

lemma freeAt (hy : W ∈ 𝓝 y) (hm : M.FreeAt (f y) ι) :
    L.FreeAt y ι := by
  obtain ⟨U, hU, hm'⟩ := hm
  exact ⟨W ∩ f ⁻¹' U, inter_mem hy (h.continuousAt y (mem_of_mem_nhds hy) hU),
    (h.mono Set.inter_subset_left).freeOn (fun _ h ↦ h.2) hm'⟩

lemma vbAt (hy : W ∈ 𝓝 y) (hm : M.VBAt (f y)) :
    L.VBAt y := by
  obtain ⟨ι, _, hm'⟩ := hm
  exact (h.freeAt hy hm').vbAt

lemma presAt (hy : W ∈ 𝓝 y) (hm : M.PresAt (f y) ι κ) :
    L.PresAt y ι κ := by
  obtain ⟨U, hU, hm'⟩ := hm
  exact ⟨W ∩ f ⁻¹' U, inter_mem hy (h.continuousAt y (mem_of_mem_nhds hy) hU),
    (h.mono Set.inter_subset_left).presOn (fun _ h ↦ h.2) hm'⟩

lemma fpAt (hy : W ∈ 𝓝 y) (hm : M.FPAt (f y)) :
    L.FPAt y := by
  obtain ⟨ι, κ, _, _, hm'⟩ := hm
  exact (h.presAt hy hm').fpAt

lemma qcAt (hy : W ∈ 𝓝 y) (hm : M.QCAt (f y)) :
    L.QCAt y := by
  obtain ⟨ι, κ, hm'⟩ := hm
  exact (h.presAt hy hm').qcAt

end IsPullOn

end ModSh
end OAI.NumberTheory.Transcendence
