module

public import OAI.NumberTheory.Transcendence.Geo.QC.Defs

/-!
# Free sheaf API

Maps from a free sheaf are regular iff their columns are regular.
We include a criterion for testing properties of germs on generators.
Then basic generator/presentation methods including changing universes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)} {M : ModSh.{0,u,v} R} {N : ModSh R}
variable {x : X} {U : Set X} {ι κ ι' κ' : Type*}

namespace ModSh

/-- Induct on a regular germ in a span. The predicate is on raw sections;
it can depend on regularity by using a conclusion of the form `RegAt ... → ...`. -/
lemma regAt_span_induction (P : M.Raw → Prop) {s : M.Raw} (hs : M.RegAt x s)
    {S : Set (M x)} (h : s x ∈ Submodule.span (R x) S)
    (mem : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ P t)
    (congr : ∀ s t, M.RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → P s → P t)
    (zero : P 0)
    (add : ∀ s t, M.RegAt x s → M.RegAt x t → P s → P t → P (s + t))
    (smul : ∀ a s, R.RegAt x a → M.RegAt x s → P s → P (a • s)) :
    P s := by
  have hex (m : M x) (hm : m ∈ Submodule.span (R x) S) :
      ∃ t, M.RegAt x t ∧ t x = m ∧ P t := by
    induction hm using Submodule.span_induction with
    | mem m hm => exact mem m hm
    | zero => exact ⟨0, M.regAt_zero x, rfl, zero⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl, pt⟩ := jh
      exact ⟨s + t, hs.add ht, rfl, add s t hs ht ps pt⟩
    | smul a _ _ ih =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl⟩ := R.exists_regAt a
      exact ⟨t • s, ht.smul hs, rfl, smul t s ht hs ps⟩
  obtain ⟨t, ht, e, pt⟩ := hex _ h
  exact congr t s ht (ht.eventuallyEq hs e) pt

lemma regAt_apply_of_span {f : ∀ y, M y →ₗ[R y] N y} {S : Set (M x)}
    {s : M.Raw} (hs : M.RegAt x s) (h : s x ∈ Submodule.span (R x) S)
    (hf : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ N.RegAt x (fun y ↦ f y (t y))) :
    N.RegAt x (fun y ↦ f y (s y)) := by
  refine regAt_span_induction (fun s ↦ N.RegAt x (fun y ↦ f y (s y))) hs h hf
    (fun _ _ _ e ht ↦ ht.congr (e.mono fun y hy ↦ congrArg (f y) hy)) ?_
    (fun s t _ _ hs ht ↦ ?_) (fun a s ha _ hs ↦ ?_)
  · simpa using! N.regAt_zero x
  · simpa using! hs.add ht
  · simpa using! ha.smul hs

lemma homRegOn_of_span {f : ∀ y, M y →ₗ[R y] N y} {s : ι → M.Raw}
    (hs : ∀ i, M.RegOn U (s i))
    (hg : ∀ x ∈ U, Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤)
    (hf : ∀ i, N.RegOn U (fun y ↦ f y (s i y))) :
    M.HomRegOn N U f := by
  intro x hx _ ht
  refine regAt_apply_of_span ht ((hg x hx).ge Submodule.mem_top) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hs i hx, rfl, hf i hx⟩

end ModSh

namespace QC

variable {A P : Type*} [Semiring A] [AddCommMonoid P]

lemma free_ext {B : Type*} [Semiring B] [Module B P] {σ : A →+* B}
    {f g : (ι →₀ A) →ₛₗ[σ] P}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) :
    f = g := by
  ext i
  exact h i

variable [Module A P]

lemma linearCombination_columns (f : (ι →₀ A) →ₗ[A] P) :
    Finsupp.linearCombination A (fun i ↦ f (Finsupp.single i 1)) = f :=
  free_ext fun _ ↦ by simp

lemma span_columns (f : (ι →₀ A) →ₗ[A] P) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = LinearMap.range f := by
  rw [← Finsupp.range_linearCombination, linearCombination_columns]

lemma span_columns_top {f : (ι →₀ A) →ₗ[A] P} (hf : Surjective f) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = ⊤ := by
  rwa [span_columns, LinearMap.range_eq_top]

lemma span_generators :
    Submodule.span A (Set.range (fun i : ι ↦ Finsupp.single i (1 : A))) = ⊤ :=
  span_columns_top (f := LinearMap.id) surjective_id

end QC

namespace RingSh

lemma free_regAt_single {a : R.Raw} (ha : R.RegAt x a) (i : ι) :
    (R.free ι).RegAt x (fun y ↦ Finsupp.single i (a y)) :=
  free_regAt_iff.mpr (Free.regAt_single ha i)

variable (R) in
lemma free_regAt_single_one (x : X) (i : ι) :
    (R.free ι).RegAt x (fun _ ↦ Finsupp.single i 1) :=
  free_regAt_single (R.regAt_one x) i

variable (R) in
lemma free_regOn_single_one (U : Set X) (i : ι) :
    (R.free ι).RegOn U (fun _ ↦ Finsupp.single i 1) :=
  fun x _ ↦ R.free_regAt_single_one x i

lemma free_eventually_support {s : ∀ y, ι →₀ R y} (hs : (R.free ι).RegAt x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support :=
  Free.RegAt.eventually_support (free_regAt_iff.mp hs)

lemma free_regAt_iff_of_finite [Finite ι] {s : ∀ y, ι →₀ R y} :
    (R.free ι).RegAt x s ↔ ∀ i, R.RegAt x (fun y ↦ s y i) := by
  let := Fintype.ofFinite ι
  rw [free_regAt_iff]
  exact and_iff_left ⟨Finset.univ, Eventually.of_forall fun _ ↦ Finset.subset_univ _⟩

end RingSh

open QC

namespace ModSh

section

variable {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}

lemma HomRegOn.column (hf : (R.free ι).HomRegOn M U f) (i : ι) :
    M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regOn (R.free_regOn_single_one U i)

lemma HomRegAt.column (hf : (R.free ι).HomRegAt M x f) (i : ι) :
    M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regAt (R.free_regAt_single_one x i)

lemma homRegOn_from_free_iff :
    (R.free ι).HomRegOn M U f ↔
      ∀ i, M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  ⟨HomRegOn.column,
    homRegOn_of_span (R.free_regOn_single_one U) (fun _ _ ↦ span_generators)⟩

lemma homRegAt_from_free_iff [Finite ι] :
    (R.free ι).HomRegAt M x f ↔
      ∀ i, M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) := by
  refine ⟨HomRegAt.column, fun h ↦ ?_⟩
  refine HomRegOn.homRegAt ?_ (eventually_all.mpr fun i ↦ (h i).eventually)
  exact homRegOn_from_free_iff.mpr fun i _ hx ↦ hx i

lemma homRegOn_linearCombination {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegOn U (fun y ↦ s y i)) :
    (R.free ι).HomRegOn M U (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegOn_from_free_iff.mpr fun i ↦ by simpa using hs i

lemma homRegAt_linearCombination [Finite ι] {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegAt x (fun y ↦ s y i)) :
    (R.free ι).HomRegAt M x (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegAt_from_free_iff.mpr fun i ↦ by simpa using hs i

end

lemma genOn_iff_span :
    M.GenOn U ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegOn U (s i)) ∧
      ∀ x ∈ U, Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤ := by
  constructor
  · rintro ⟨f, hf, hs⟩
    exact ⟨_, hf.column, fun x hx ↦ span_columns_top (hs x hx)⟩
  · rintro ⟨s, hs, hg⟩
    exact ⟨fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ s i y),
      homRegOn_linearCombination hs,
      fun x hx ↦ (span_range_eq_top_iff_surjective_finsuppLinearCombination _).mp (hg x hx)⟩

lemma GenOn.generatedOn (h : M.GenOn U ι) : M.GeneratedOn U := by
  obtain ⟨s, hs, hg⟩ := genOn_iff_span.mp h
  intro x hx
  refine top_unique ((hg x hx).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hs i, rfl⟩

lemma GeneratedOn.genOn (h : M.GeneratedOn U) :
    M.GenOn U {s // M.RegOn U s} := by
  refine genOn_iff_span.mpr ⟨Subtype.val, Subtype.property, fun x hx ↦ ?_⟩
  refine top_unique ((h x hx).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨s, hs⟩, rfl⟩

lemma GenOn.of_surjective (h : M.GenOn U ι) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegOn N U f) (hs : ∀ x ∈ U, Surjective (f x)) :
    N.GenOn U ι := by
  obtain ⟨g, hg, hg'⟩ := h
  exact ⟨_, hf.comp hg, fun x hx ↦ (hs x hx).comp (hg' x hx)⟩

lemma GeneratedOn.of_surjective (h : M.GeneratedOn U) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegOn N U f) (hs : ∀ x ∈ U, Surjective (f x)) :
    N.GeneratedOn U :=
  (h.genOn.of_surjective hf hs).generatedOn

end ModSh

/-! ## Changing generator and relation sets -/

namespace QC

lemma exact_post_of_exact_pre {A B C D : Type*} [Zero D]
    {f : A → B} {p : B → C} {g : C → D}
    (hp : Surjective p) (h : Exact f (g ∘ p)) :
    Exact (p ∘ f) g := by
  rintro c
  constructor
  · obtain ⟨b, rfl⟩ := hp c
    intro e
    obtain ⟨a, rfl⟩ := (h b).mp e
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact h.apply_apply_eq_zero a

lemma surjective_lmapDomain (A : Type*) [Semiring A] {e : ι → κ} (h : Surjective e) :
    Surjective (Finsupp.lmapDomain A A e) :=
  Finsupp.mapDomain_surjective h

end QC

namespace ModSh

lemma homRegOn_lmapDomain (e : ι → κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun y ↦ Finsupp.lmapDomain (R y) (R y) e) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  simpa using R.free_regOn_single_one U (e i)

lemma homRegAt_lmapDomain (e : ι → κ) :
    (R.free ι).HomRegAt (R.free κ) x (fun y ↦ Finsupp.lmapDomain (R y) (R y) e) :=
  (homRegOn_lmapDomain e).homRegAt univ_mem

/-- Remove duplicate columns of a presentation matrix. -/
lemma HomRegOn.dedup {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}
    (hf : (R.free ι).HomRegOn M U f) :
    ∃ (ι' : Type (max u v)) (e : ι → ι') (f' : ∀ y, (ι' →₀ R y) →ₗ[R y] M y),
      Surjective e ∧ (R.free ι').HomRegOn M U f' ∧
      ∀ y, f y = (f' y).comp (Finsupp.lmapDomain (R y) (R y) e) := by
  let s : ι → M.Raw := fun i y ↦ f y (Finsupp.single i 1)
  let ι' := ULift.{u} (Set.range s)
  let e : ι → ι' := fun i ↦ ⟨⟨s i, i, rfl⟩⟩
  refine ⟨ι', e, fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ i.down.val y), ?_,
    homRegOn_linearCombination ?_, fun y ↦ free_ext fun i ↦ ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨_, i, rfl⟩
    exact hf.column i
  · simp [e, s]

lemma PresOn.resize (h : M.PresOn U ι κ) :
    ∃ ι' κ' : Type (max u v), M.PresOn U ι' κ' := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨ι', p, g', hp, hg', eg⟩ := hg.dedup
  obtain ⟨κ', q, f', hq, hf', ef⟩ := ((homRegOn_lmapDomain p).comp hf).dedup
  refine ⟨ι', κ', g', f', hg', hf', fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hs y hy
    rw [eg] at h
    exact Surjective.of_comp h
  · have h := he y hy
    rw [eg] at h
    apply (surjective_lmapDomain (R y) hq).comp_exact_iff_exact.mp
    rw [← ef]
    rw [LinearMap.coe_comp]
    exact exact_post_of_exact_pre (surjective_lmapDomain (R y) hp) h

lemma PresAt.qcAt (h : M.PresAt x ι κ) : M.QCAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨ι', κ', h'⟩ := hU.resize
  exact ⟨ι', κ', U, hx, h'⟩

lemma FreeAt.qcAt (h : M.FreeAt x ι) : M.QCAt x := (h.presAt ι).qcAt

lemma FPAt.qcAt (h : M.FPAt x) : M.QCAt x := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.qcAt

lemma VBAt.qcAt (h : M.VBAt x) : M.QCAt x := h.fpAt.qcAt
lemma FP.qc (h : M.FP) : M.QC := fun x ↦ (h x).qcAt
lemma VB.qc (h : M.VB) : M.QC := h.fp.qc

lemma homRegOn_domLCongr (e : ι ≃ κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun _ ↦ (Finsupp.domLCongr e).toLinearMap) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  simpa using R.free_regOn_single_one U (e i)

/-- Change index sets by equivalences. -/
lemma GenOn.reindex (h : M.GenOn U ι) (e : ι ≃ ι') : M.GenOn U ι' := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp (homRegOn_lmapDomain e.symm),
    fun y hy ↦ (hs y hy).comp (surjective_lmapDomain (R y) e.symm.surjective)⟩

lemma FreeOn.reindex (h : M.FreeOn U ι) (e : ι ≃ ι') : M.FreeOn U ι' := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨_, hg.comp (homRegOn_domLCongr e.symm),
    fun y hy ↦ (hb y hy).comp (Finsupp.domLCongr e.symm).bijective⟩

lemma PresOn.reindex (h : M.PresOn U ι κ) (e : ι ≃ ι') (d : κ ≃ κ') :
    M.PresOn U ι' κ' := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  refine ⟨_, _, hg.comp (homRegOn_domLCongr e.symm),
    ((homRegOn_domLCongr e).comp hf).comp (homRegOn_lmapDomain d.symm),
    fun y hy ↦ (hs y hy).comp (Finsupp.domLCongr e.symm).surjective, fun y hy ↦ ?_⟩
  apply (surjective_lmapDomain (R y) d.symm.surjective).comp_exact_iff_exact.mpr
  exact ((Finsupp.domLCongr e).conj_exact_iff_exact _ _).mpr (he y hy)

lemma GenAt.ftAt [Finite ι] (h : M.GenAt x ι) : M.FTAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨Fin n, inferInstance, U, hx, hU.reindex e⟩

lemma FreeAt.vbAt [Finite ι] (h : M.FreeAt x ι) : M.VBAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨Fin n, inferInstance, U, hx, hU.reindex e⟩

lemma PresAt.fpAt [Finite ι] [Finite κ] (h : M.PresAt x ι κ) : M.FPAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, ⟨d⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨Fin m, Fin n, inferInstance, inferInstance, U, hx, hU.reindex e d⟩

/-! ## Transport -/

section

variable {f : ∀ y, M y →ₗ[R y] N y}

lemma PresOn.of_bijective (h : M.PresOn U ι κ) (hf : M.HomRegOn N U f)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    N.PresOn U ι κ := by
  obtain ⟨g, r, hg, hr, hs, he⟩ := h
  exact ⟨_, r, hf.comp hg, hr, fun y hy ↦ (hb y hy).2.comp (hs y hy),
    fun y hy ↦ (hb y hy).1.comp_exact_iff_exact.mpr (he y hy)⟩

lemma FreeOn.of_bijective (h : M.FreeOn U ι) (hf : M.HomRegOn N U f)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    N.FreeOn U ι := by
  obtain ⟨g, hg, hb'⟩ := h
  exact ⟨_, hf.comp hg, fun y hy ↦ (hb y hy).comp (hb' y hy)⟩

lemma GenAt.of_surjective (h : M.GenAt x ι) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Surjective (f y)) :
    N.GenAt x ι := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono fun _ h ↦ h.1.1).of_surjective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

lemma FTAt.of_surjective (h : M.FTAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Surjective (f y)) :
    N.FTAt x := by
  obtain ⟨ι, _, h'⟩ := h
  exact (h'.of_surjective hf hb).ftAt

lemma FT.of_surjective (h : M.FT) (g : M.Hom N) (hb : ∀ y, Surjective (g y)) :
    N.FT :=
  fun x ↦ (h x).of_surjective (g.homRegAt x) (Eventually.of_forall hb)

lemma FreeAt.of_bijective (h : M.FreeAt x ι) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.FreeAt x ι := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono fun _ h ↦ h.1.1).of_bijective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

lemma VBAt.of_bijective (h : M.VBAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.VBAt x := by
  obtain ⟨ι, _, h'⟩ := h
  exact (h'.of_bijective hf hb).vbAt

lemma VB.of_bijective (h : M.VB) (g : M.Hom N) (hb : ∀ y, Bijective (g y)) :
    N.VB :=
  fun x ↦ (h x).of_bijective (g.homRegAt x) (Eventually.of_forall hb)

lemma PresAt.of_bijective (h : M.PresAt x ι κ) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.PresAt x ι κ := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono fun _ h ↦ h.1.1).of_bijective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

lemma FPAt.of_bijective (h : M.FPAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.FPAt x := by
  obtain ⟨ι, κ, _, _, h'⟩ := h
  exact (h'.of_bijective hf hb).fpAt

lemma FP.of_bijective (h : M.FP) (g : M.Hom N) (hb : ∀ y, Bijective (g y)) :
    N.FP :=
  fun x ↦ (h x).of_bijective (g.homRegAt x) (Eventually.of_forall hb)

lemma QCAt.of_bijective (h : M.QCAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.QCAt x := by
  obtain ⟨ι, κ, h'⟩ := h
  exact (h'.of_bijective hf hb).qcAt

lemma QC.of_bijective (h : M.QC) (g : M.Hom N) (hb : ∀ y, Bijective (g y)) :
    N.QC :=
  fun x ↦ (h x).of_bijective (g.homRegAt x) (Eventually.of_forall hb)

end

/-! ## Examples -/

lemma freeOn_iff_subsingleton [IsEmpty ι] :
    M.FreeOn U ι ↔ ∀ x ∈ U, Subsingleton (M x) := by
  constructor
  · rintro ⟨_, _, hb⟩ x hx
    exact (hb x hx).2.subsingleton
  · intro h
    exact ⟨_, homRegOn_zero .., fun x hx ↦
      ⟨fun _ _ _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0, (h x hx).allEq ..⟩⟩⟩

lemma vbAt_of_subsingleton (h : ∀ᶠ y in 𝓝 x, Subsingleton (M y)) :
    M.VBAt x :=
  ⟨Empty, inferInstance, _, h, freeOn_iff_subsingleton.mpr fun _ hy ↦ hy⟩

lemma vb_of_subsingleton (h : ∀ y, Subsingleton (M y)) : M.VB :=
  fun _ ↦ vbAt_of_subsingleton (Eventually.of_forall h)

lemma FreeOn.vb [Finite ι] (h : M.FreeOn Set.univ ι) : M.VB :=
  fun _ ↦ FreeAt.vbAt ⟨_, univ_mem, h⟩

lemma PresOn.qc (h : M.PresOn Set.univ ι κ) : M.QC :=
  fun _ ↦ PresAt.qcAt ⟨_, univ_mem, h⟩

lemma FreeOn.qc (h : M.FreeOn Set.univ ι) : M.QC := (h.presOn ι).qc

lemma homRegOn_lapply (i : ι) :
    (R.free ι).HomRegOn R.self U (fun _ ↦ Finsupp.lapply i) :=
  fun _ _ _ h ↦ (RingSh.free_regAt_iff.mp h).1 i

end ModSh

namespace RingSh

variable (R)

lemma freeOn_self (U : Set X) : R.self.FreeOn U Unit :=
  ⟨_, ModSh.homRegOn_lapply (), fun _ _ ↦ (Finsupp.uniqueAddEquiv ()).bijective⟩

lemma vb_self : R.self.VB := (R.freeOn_self _).vb

lemma generated_self : R.self.Generated := (R.freeOn_self _).genOn.generatedOn

variable (ι)

lemma freeOn_free (U : Set X) : (R.free ι).FreeOn U ι :=
  ⟨_, ModSh.homRegOn_id .., fun _ _ ↦ bijective_id⟩

lemma vb_free [Finite ι] : (R.free ι).VB := (R.freeOn_free ι _).vb

lemma qc_free : (R.free ι).QC := (R.freeOn_free ι _).qc

lemma generated_free : (R.free ι).Generated := (R.freeOn_free ι _).genOn.generatedOn

end RingSh
end OAI.NumberTheory.Transcendence
