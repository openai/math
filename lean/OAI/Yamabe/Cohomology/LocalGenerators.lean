module

public import OAI.Yamabe.Cohomology.Trace
public import OAI.Yamabe.Cohomology.SupportedCosheaf
public import Mathlib.Topology.GDelta.MetrizableSpace
import OAI.Yamabe.Cohomology.ThomNaturality

namespace OAI

/-!
# Positive local generators, trace and signed count
-/

noncomputable section

public section

/-!
## From positive local generators to global trace

Relative to a spread of compactly supported cochain spaces, we formulate
an orientation via 'local generators': a local generator at a point is a fixed normalized choice
of top compactly supported class, supported at the point, generating locally.
We prove abstractly that local generators yield a trace by patching traces on top
cycles. No chain/simplicial model or orientability covers are needed.

This section is independent of the geometric realization
of local generators.
-/

namespace Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf

open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {E : RationalComplex} (s : SupportCosheaf X E) (Tok : X → E → Prop)

/-- Over this open, compactly supported cohomology has one generator,
represented by any local generator. -/
structure Fundamental (U : Opens X) : Prop where
  nonexact {x : X} (hx : x ∈ U) (a : E) (ha : Tok x a) :
    ¬ ∃ b ∈ s.subspace U, E.d b = a
  equal {x y : X} (hx : x ∈ U) (hy : y ∈ U) (a b : E) (ha : Tok x a) (hb : Tok y b) :
    ∃ c ∈ s.subspace U, E.d c = a - b
  generate {x : X} (hx : x ∈ U) (a : E) (ha : Tok x a)
    (z : E) (hz : z ∈ s.subspace U) (hd : E.d z = 0) :
    ∃ q : ℚ, ∃ b ∈ s.subspace U, E.d b = z - q • a

structure Orientation (d : ℤ) : Prop where
  graded : s.Graded
  exact : ∀ U, s.Exact (d+1) U
  exists_generator : ∀ x, ∃ a, Tok x a
  cycle {x : X} {U : Opens X} {a : E} :
    x ∈ U → Tok x a → a ∈ s.cycles d U
  basis : ∀ (x : X) (U : Opens X), x ∈ U →
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ s.Fundamental Tok V

structure TraceOn (U : Opens X) (τ : E →ₗ[ℚ] ℚ) : Prop where
  normalized {x : X} {a : E} : x ∈ U → Tok x a → τ a = 1
  d {b : E} : b ∈ s.subspace U → τ (E.d b) = 0

variable {s Tok} {U V : Opens X} {τ : E →ₗ[ℚ] ℚ}

lemma TraceOn.mono (h : s.TraceOn Tok U τ) (hVU : V ≤ U) :
    s.TraceOn Tok V τ where
  normalized hx := h.normalized (hVU hx)
  d hb := h.d (s.mono hVU hb)

lemma Fundamental.traceOn (h : s.Fundamental Tok U)
    {x : X} (hx : x ∈ U) {a : E} (ha : Tok x a) :
    ∃ τ, s.TraceOn Tok U τ := by
  have hn : a ∉ (s.subspace U).map E.d := h.nonexact hx a ha
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hn
  push Not at hn
  obtain ⟨φ, hφ, hne⟩ := hn
  let τ := (φ a)⁻¹ • φ
  have hd (b : E) (hb : b ∈ s.subspace U) : τ (E.d b) = 0 := by
    have := (Submodule.mem_dualAnnihilator _).mp hφ _ ⟨b, hb, rfl⟩
    rw [show τ (E.d b) = _ from LinearMap.smul_apply .., this, smul_zero]
  refine ⟨τ, ⟨?_, hd _⟩⟩
  intro y b hy hb
  obtain ⟨c, hc, he⟩ := h.equal hy hx b a hb ha
  have ha1 : τ a = 1 := inv_mul_cancel₀ hne
  rw [← ha1, ← sub_eq_zero, ← map_sub, ← he, hd c hc]

lemma Fundamental.boundary (h : s.Fundamental Tok U) (ht : s.TraceOn Tok U τ)
    {x : X} (hx : x ∈ U) {a : E} (ha : Tok x a)
    {z : E} (hz : z ∈ s.subspace U) (hd : E.d z = 0) (h0 : τ z = 0) :
    ∃ b ∈ s.subspace U, E.d b = z := by
  obtain ⟨q, b, hb, he⟩ := h.generate hx a ha z hz hd
  have hh := ht.d hb
  rw [he, map_sub, h0, map_smul, ht.normalized hx ha, smul_eq_mul, mul_one,
    sub_eq_zero] at hh
  rw [← hh, zero_smul, sub_zero] at he
  exact ⟨b, hb, he⟩

private lemma cover_le (s : SupportCosheaf X E) (U : Opens X) (P : Submodule ℚ E)
    (h : ∀ x ∈ U, ∃ V : Opens X, x ∈ V ∧ s.subspace V ≤ P) :
    s.subspace U ≤ P := by
  choose V hx hv using (fun x : U => h x x.2)
  have : U ≤ ⨆ x, V x :=
    fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
  exact (s.mono this).trans ((s.iSup V).le.trans (iSup_le hv))

namespace Orientation

variable {d : ℤ} (o : s.Orientation Tok d)

@[expose] def topCycles : SupportCosheaf X E :=
  s.topCycles o.graded d o.exact

include o

/-- The local generators and boundaries span all top cycles on every open. -/
lemma generate (U : Opens X) (P : Submodule ℚ E)
    (ht : ∀ x ∈ U, ∃ a, Tok x a ∧ a ∈ P)
    (hd : ∀ b ∈ s.subspace U, E.d b ∈ P) :
    s.cycles d U ≤ P := by
  refine o.topCycles.cover_le U P fun x hx => ?_
  obtain ⟨V, hxV, hVU, h⟩ := o.basis x U hx
  refine ⟨V, hxV, ?_⟩
  intro z hz
  obtain ⟨a, ha, haP⟩ := ht x hx
  obtain ⟨q, b, hb, he⟩ := h.generate hxV a ha z hz.1 hz.2.2
  rw [← (eq_sub_iff_add_eq).mp he]
  exact P.add_mem (hd b (s.mono hVU hb)) (P.smul_mem q haP)

lemma trace_unique {τ' : E →ₗ[ℚ] ℚ} (h : s.TraceOn Tok U τ)
    (h' : s.TraceOn Tok U τ') {z : E} (hz : z ∈ s.cycles d U) :
    τ z = τ' z := by
  let P := τ.eqLocus τ'
  suffices s.cycles d U ≤ P from this hz
  refine o.generate U P (fun x hx => ?_) (fun _ hb => (h.d hb).trans (h'.d hb).symm)
  obtain ⟨a, ha⟩ := o.exists_generator x
  exact ⟨a, ha, (h.normalized hx ha).trans (h'.normalized hx ha).symm⟩

lemma exists_trace : ∃ τ : E →ₗ[ℚ] ℚ,
    s.TraceOn Tok ⊤ τ ∧ (∀ a, τ (E.p d a) = τ a) := by
  have loc (x : X) : ∃ U : Opens X, ∃ τ, x ∈ U ∧ s.TraceOn Tok U τ := by
    obtain ⟨U, hx, -, h⟩ := o.basis x ⊤ trivial
    obtain ⟨a, ha⟩ := o.exists_generator x
    obtain ⟨τ, ht⟩ := h.traceOn hx ha
    exact ⟨U, τ, hx, ht⟩
  choose W t hx ht using loc
  obtain ⟨τ, hτ⟩ := o.topCycles.glue W t (fun x y z hz =>
    o.trace_unique ((ht x).mono inf_le_left) ((ht y).mono inf_le_right) hz)
  refine ⟨τ.comp (E.p d), ⟨?_, ?_⟩, by intro a; simp⟩
  · intro x a _ ha
    have hc := o.cycle (hx x) ha
    rw [LinearMap.comp_apply, hc.2.1.eq, hτ x a hc]
    exact (ht x).normalized (hx x) ha
  · suffices s.subspace ⊤ ≤ LinearMap.ker ((τ.comp (E.p d)).comp E.d) from
      fun _ hb => this hb
    refine s.cover_le _ _ (fun x _ => ⟨W x, hx x, ?_⟩)
    intro b hb
    change τ (E.p d (E.d b)) = 0
    have hc : E.p d (E.d b) ∈ s.cycles d (W x) :=
      ⟨o.graded.p _ (o.graded.d hb), E.hasDegree_p .., by rw [E.pd, E.d_comp_d]⟩
    rw [hτ x _ hc, E.pd]
    exact (ht x).d (o.graded.p _ hb)

end Orientation
end Yamabe.Cohomology.AlexanderSpanier.SupportCosheaf

/-!
## Positive local generators and signed count
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
  {D : ℤ} {t : TraceAtlas D X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {x : X} {a : cochainComplex X} {U : Opens X}

omit [MetrizableSpace X] in
lemma incl_open (U : Opens X) : IsOpenEmbedding (incl U) :=
  U.isOpenEmbedding'

omit [MetrizableSpace X] in
lemma incl_range (U : Opens X) : range (incl U) = ↑U :=
  Subtype.range_val

omit [MetrizableSpace X] in
lemma push_pull (hs : supp a ⊆ (U : Set X)) :
    cochainComplex.push (incl U) (cochainComplex.pull (incl U) a) = a :=
  cochainComplex.push_pull (incl_open U) ((incl_range U).symm ▸ hs)

omit [MetrizableSpace X] in
lemma LocalGenerator.within (ha : t.LocalGenerator x a) (hx : x ∈ U) :
    a ∈ Ac.within (U : Set X) :=
  ⟨compactSupport.of_subset isCompact_singleton ha.1,
    ha.1.trans (singleton_subset_iff.mpr hx)⟩

omit [MetrizableSpace X] in
lemma LocalGenerator.is (ha : t.LocalGenerator x a) : (cochainComplex X).HasDegree D a := by
  obtain ⟨hs, E, gE, mE, hE, o, f, U, c, hp, hx, -, -, he⟩ := ha
  have hw : supp a ⊆ (U : Set X) := hs.trans (singleton_subset_iff.mpr hx)
  have hi : (cochainComplex U).HasDegree D (cochainComplex.pull (incl U) a) := by
    rw [he, ← t.dim hp]
    exact (is_thom ..).A_pull _
  have he' : cochainComplex.pull (incl U) ((cochainComplex X).p D a) = cochainComplex.pull (incl U) a := by
    rw [← cochainComplex.p_pull, hi.eq]
  exact (push_pull ((supp_p ..).trans hw)).symm.trans
    ((congrArg (cochainComplex.push (incl U)) he').trans (push_pull hw))

omit [MetrizableSpace X] in
lemma LocalGenerator.closed (ha : t.LocalGenerator x a) : (cochainComplex X).d a = 0 := by
  obtain ⟨hs, E, gE, mE, hE, o, f, U, c, -, hx, -, -, he⟩ := ha
  have hw : supp a ⊆ (U : Set X) := hs.trans (singleton_subset_iff.mpr hx)
  rw [← push_pull ((supp_d _).trans hw), ← cochainComplex.d_pull, he, cochainComplex.d_pull,
    d_thom, map_zero, map_zero]

/-- Every positive chart gives a local generator. -/
lemma exists_localGenerator_chart {o : LinearOrientation E} {f : X → E} (hp : t.positive o f x)
    (hx : x ∈ U) {c : C(U,E)} (hc : ∀ z, c z = f z.val) (ec : IsOpenEmbedding c) :
    ∃ a, t.LocalGenerator x a ∧ cochainComplex.pull (incl U) a = cochainComplex.pull c (thom o (f x)) := by
  let b := cochainComplex.pull c (thom o (f x))
  have hs : supp b ⊆ {(⟨x, hx⟩ : U)} := by
    intro z hz
    have he : c z = f x := supp_thom o (f x) (supp_pull _ _ hz)
    exact ec.injective (he.trans (hc ⟨x, hx⟩).symm)
  have hb := (compactSupport.of_subset isCompact_singleton hs).closed (incl U)
  have eq := cochainComplex.pull_push (incl_open U) hb
  refine ⟨cochainComplex.push (incl U) b,
    ⟨?_, E, _, _, _, o, f, U, c, hp, hx, hc, ec, eq⟩, eq⟩
  rw [supp_push (incl_open U) hb]
  exact (image_mono hs).trans (image_singleton ..).subset

lemma exists_localGenerator (t : TraceAtlas D X) (x : X) : ∃ a, t.LocalGenerator x a := by
  obtain ⟨E, gE, mE, hE, o, f, hp⟩ := t.cover x
  obtain ⟨V, hV, hx, ec⟩ := t.chart hp
  let U : Opens X := ⟨V, hV⟩
  let c : C(U,E) := ⟨_, ec.continuous⟩
  obtain ⟨a, ha, -⟩ := exists_localGenerator_chart (U := U) (c := c) hp hx (fun _ => rfl) ec
  exact ⟨a, ha⟩

variable {τ : cochainComplex X →ₗ[ℚ] ℚ}

omit [MetrizableSpace X] in
/-- Additivity for a cochain supported on finitely many points when its germs
can be split off individually. -/
private lemma finite_add (τ : cochainComplex X →ₗ[ℚ] ℚ) (s : Finset X) (v : X → ℚ)
    (hs : supp a ⊆ ↑s)
    (h : ∀ x ∈ s, ∃ b : cochainComplex X, supp b ⊆ {x} ∧ GermEq x a b ∧ τ b = v x) :
    τ a = ∑ x ∈ s, v x := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    rw [Finset.coe_empty, subset_empty_iff, supp_eq_empty] at hs
    rw [hs, map_zero, Finset.sum_empty]
  | @insert x s hx ih =>
    obtain ⟨b, hb, he, hv⟩ := h x (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hx, ← sub_eq_iff_eq_add', ← hv, ← map_sub]
    apply ih
    · have hx' : x ∉ supp (a-b) := notMem_supp.mpr (GermEq.sub_zero.mpr he)
      intro y hy
      have hyx : y ≠ x := by rintro rfl; exact hx' hy
      rcases supp_sub a b hy with ha|hyb
      · exact (Finset.mem_insert.mp (hs ha)).resolve_left hyx
      · exact (hyx (hb hyb)).elim
    · intro y hy
      obtain ⟨c, hc, hec, hvc⟩ := h y (Finset.mem_insert_of_mem hy)
      refine ⟨c, hc, ?_, hvc⟩
      have hyx : y ≠ x := by rintro rfl; exact hx hy
      have hn : GermEq y b 0 := notMem_supp.mp fun hyb => hyx (hb hyb)
      simpa only [sub_zero] using hec.sub hn

lemma IsTrace.signed (ht : t.IsTrace τ) (f : C(X,E)) (o : LinearOrientation E) (y : E) (sgn : X → ℤˣ)
    (hf : (f ⁻¹' {y}).Finite)
    (hsign : ∀ x, f x = y → t.positive (sgn x • o) f x) :
    τ (cochainComplex.pull f (thom o y)) = ∑ x ∈ hf.toFinset, ((sgn x : ℤ) : ℚ) := by
  apply finite_add
  · rw [Finite.coe_toFinset]
    exact (supp_pull ..).trans (preimage_mono (supp_thom ..))
  intro x hx
  have hy : f x = y := hf.mem_toFinset.mp hx
  obtain ⟨V, hV, hxV, ec⟩ := t.chart (hsign x hy)
  let U : Opens X := ⟨V, hV⟩
  obtain ⟨b, hb, he⟩ := exists_localGenerator_chart (U := U) (c := f.comp (incl U))
      (hsign x hy) hxV (fun _ => rfl) ec
  refine ⟨sgn x • b, (supp_sign_smul ..).subset.trans hb.1, ?_, ?_⟩
  · have h : cochainComplex.pull (incl U) (cochainComplex.pull f (thom o y)) = cochainComplex.pull (incl U) (sgn x • b) := by
      rw [map_sign_smul, he, hy, thom_smul, map_sign_smul, ← cochainComplex.pull_comp]
      rcases Int.units_eq_one_or (sgn x) with e|e <;> simp [e, Units.neg_smul]
    exact (cochainComplex.pull_eq (incl_open U).isOpenMap).mp h ⟨x, hxV⟩
  · rw [sign_smul_eq_rat, map_smul, ht.normalized hb, smul_eq_mul, mul_one]

section Restrict

variable {V : Opens X}

@[expose] def inclTo (h : V ≤ U) : C(V,U) :=
  ⟨_, (Opens.isOpenEmbedding_of_le h).continuous⟩

omit [MetrizableSpace X] in
lemma sub_open (h : V ≤ U) : IsOpenEmbedding (inclTo h) :=
  Opens.isOpenEmbedding_of_le h

omit [MetrizableSpace X] in
lemma pull_sub (h : V ≤ U) (a : cochainComplex X) :
    cochainComplex.pull (incl V) a = cochainComplex.pull (inclTo h) (cochainComplex.pull (incl U) a) :=
  cochainComplex.pull_comp (incl U) (inclTo h) a

/-- A coboundary comparison supported at one point can be proved in
an open neighborhood. -/
lemma exact_point (hx : x ∈ U) {b : cochainComplex X}
    (ha : supp a ⊆ {x}) (hb : supp b ⊆ {x})
    (he : CohomologousOn (incl U ⁻¹' {x}) (cochainComplex.pull (incl U) a) (cochainComplex.pull (incl U) b)) :
    CohomologousOn {x} a b := by
  obtain ⟨p, hp, ep⟩ := he
  have hpx : supp p ⊆ {(⟨x, hx⟩ : U)} :=
    fun _ hz => Subtype.ext (hp hz)
  have hc := (compactSupport.of_subset isCompact_singleton hpx).closed (incl U)
  refine ⟨cochainComplex.push (incl U) p, ?_, ?_⟩
  · rw [supp_push (incl_open U) hc]
    exact image_subset_iff.mpr hp
  · have hxU : {x} ⊆ (U : Set X) := singleton_subset_iff.mpr hx
    rw [cochainComplex.d_push (incl_open U) hc, ep, map_sub,
      push_pull (ha.trans hxU), push_pull (hb.trans hxU)]

/-- Local extension preserving control on support. -/
lemma extend_near (hx : x ∈ U) (c : cochainComplex U) :
    ∃ (V : Opens X) (h : V ≤ U) (b : cochainComplex X),
      x ∈ V ∧ supp b ⊆ incl U '' supp c ∧ cochainComplex.pull (incl V) b = cochainComplex.pull (inclTo h) c := by
  obtain ⟨b, hb⟩ := cochainComplex.pull_surjective _ (incl_open U).injective c
  obtain ⟨W, hW, hxW, hcl⟩ :=
    normal_exists_closure_subset isClosed_singleton U.isOpen (singleton_subset_iff.mpr hx)
  let V : Opens X := ⟨W, hW⟩
  have h : V ≤ U := subset_closure.trans hcl
  refine ⟨V, h, cochainComplex.indicator W * b, hxW rfl, ?_, ?_⟩
  · intro y hy
    obtain ⟨hyW, hyb⟩ := supp_mul _ _ hy
    rw [supp_indicator] at hyW
    rw [← hb, supp_pull_of_open (incl_open U).isOpenMap]
    exact ⟨⟨y, hcl hyW⟩, hyb, rfl⟩
  · have e : cochainComplex.pull (incl V) (cochainComplex.indicator W) = 1 := by
      rw [← map_one (cochainComplex.pull (incl V)), cochainComplex.pull_eq (incl_open V).isOpenMap]
      exact fun z => cochainComplex.near_indicator (hW.mem_nhds z.property)
    rw [map_mul, e, one_mul, pull_sub h b, hb]

end Restrict
end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

/-!
## Compatibility of local generators at the same point
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
  {D : ℤ} {t : TraceAtlas D X}
  {x : X} {a b : cochainComplex X}

lemma LocalGenerator.eqExactOn (ha : t.LocalGenerator x a) (hb : t.LocalGenerator x b) :
    CohomologousOn {x} a b := by
  obtain ⟨sa, E, gE, mE, kE, o, f, U, c, hp, hxU, hc, ec, ea⟩ := ha
  obtain ⟨sb, F, gF, mF, kF, p, g, V, d, hq, hxV, hd, ed, eb⟩ := hb
  obtain ⟨L, hm, hl⟩ := t.compare hp hq
  let W := U ⊓ V
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hu : W ≤ U := inf_le_left
  have hv : W ≤ V := inf_le_right
  let α := c.comp (inclTo hu)
  let β := d.comp (inclTo hv)
  have hα (z : W) : α z = f z.val := hc _
  have hβ (z : W) : β z = g z.val := hd _
  let z₀ : W := ⟨x, hxW⟩
  have hx (z : W) : α z = f x ↔ z = z₀ := by
    rw [show f x = α z₀ from (hα z₀).symm]
    exact (ec.comp (sub_open hu)).injective.eq_iff
  have hy (z : W) : β z = g x ↔ z = z₀ := by
    rw [show g x = β z₀ from (hβ z₀).symm]
    exact (ed.comp (sub_open hv)).injective.eq_iff
  apply exact_point hxW sa sb
  rw [pull_sub hu a, pull_sub hv b, ea, eb, ← cochainComplex.pull_comp, ← cochainComplex.pull_comp, ← hm]
  refine (thom_change o (f x) (g x) α β L
    (fun z => (hx z).trans (hy z).symm) ?_).mono (fun z hz => ?_)
  · intro z hz
    obtain rfl := (hx z).mp hz
    simp only [hα, hβ]
    exact hl.comp_tendsto (continuous_subtype_val.tendsto z₀)
  · exact congrArg Subtype.val ((hx z).mp hz)

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

/-!
## Applying abstract trace gluing to Alexander–Spanier
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
  {D : ℤ} {t : TraceAtlas D X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Proof obligation for Alexander–Spanier trace construction. -/
structure Oriented (t : TraceAtlas D X) : Prop where
  vanishesAbove (U : Opens X) : (Ac.spread X).VanishesAbove D U
  basis (x : X) (U : Opens X) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ (Ac.spread X).Fundamental t.LocalGenerator V

namespace Oriented
variable (h : t.Oriented)
include h

theorem orientation : (Ac.spread X).Orientation t.LocalGenerator D where
  graded := Ac.graded X
  exact U := h.vanishesAbove U _ (lt_add_one D)
  exists_generator := t.exists_localGenerator
  cycle hx ha := ⟨ha.within hx, ha.is, ha.closed⟩
  basis := h.basis

theorem tr_spec : t.IsTrace t.trace := by
  obtain ⟨τ, ht, hp⟩ := h.orientation.exists_trace
  exact t.tr_spec_of_exists ⟨τ, ⟨fun ha => ht.normalized trivial ha,
    fun hc => ht.d (Ac.mem_spread_top.mpr hc), hp⟩⟩

theorem traceOn (U : Opens X) : (Ac.spread X).TraceOn t.LocalGenerator U t.trace where
  normalized _ := h.tr_spec.normalized
  d hb := h.tr_spec.coboundary hb.1

end Oriented

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

/-!
## Transferring local generator computations
-/

namespace Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

open Topology TopologicalSpace Set Yamabe.Fredholm

variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
  {D : ℤ} {t : TraceAtlas D X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Opens X}

private def bd (X : Type*) [TopologicalSpace X] : Submodule ℚ (cochainComplex X) :=
  (Ac.within univ).map (cochainComplex X).d

private lemma mem_bd {X : Type*} [TopologicalSpace X] {a : cochainComplex X} :
    a ∈ bd X ↔ ∃ b : cochainComplex X, compactSupport b ∧ (cochainComplex X).d b = a := by
  simp [bd]

private lemma pull_compactSupport {a : cochainComplex X} (ha : a ∈ (Ac.spread X).subspace U) :
    compactSupport (cochainComplex.pull (incl U) a) :=
  ha.1.pull_open (incl_open _) (by rw [incl_range]; exact ha.2)

private lemma transfer {a : cochainComplex X} (ha : a ∈ (Ac.spread X).subspace U)
    (he : cochainComplex.pull (incl U) a ∈ bd U) :
    ∃ b ∈ (Ac.spread X).subspace U, (cochainComplex X).d b = a := by
  obtain ⟨p, hp, e⟩ := mem_bd.mp he
  refine ⟨cochainComplex.push (incl U) p, ⟨hp.push (incl_open _),
    (cochainComplex.supp_push_subset ..).trans (incl_range U).subset⟩, ?_⟩
  rw [cochainComplex.d_push (incl_open _) (hp.closed _), e, push_pull ha.2]

lemma fundamental_of_chart {f : X → E} {o : LinearOrientation E}
    {c : C(U,E)} (hc : ∀ z, c z = f z.val) (ec : IsOpenEmbedding c)
    (hp : ∀ x ∈ U, t.positive o f x)
    (gen : ∀ (x : U) (a : cochainComplex U), IsCompact (supp a) → (cochainComplex U).d a = 0 →
      ∃! q : ℚ, ∃ b : cochainComplex U, IsCompact (supp b) ∧
        (cochainComplex U).d b = a - q • cochainComplex.pull c (thom o (c x)))
    (move : ∀ x y : U, ∃ b : cochainComplex U, IsCompact (supp b) ∧
      (cochainComplex U).d b = cochainComplex.pull c (thom o (c x)) - cochainComplex.pull c (thom o (c y))) :
    (Ac.spread X).Fundamental t.LocalGenerator U := by
  have compare (x : U) (a : cochainComplex X) (ha : t.LocalGenerator x.val a) :
      cochainComplex.pull (incl U) a - cochainComplex.pull c (thom o (c x)) ∈ bd U := by
    obtain ⟨z, hz, e⟩ := exists_localGenerator_chart (hp _ x.2) x.2 hc ec
    obtain ⟨p, hs, ep⟩ := ha.eqExactOn hz
    have hmem : p ∈ (Ac.spread X).subspace U :=
      ⟨compactSupport.of_subset isCompact_singleton hs, hs.trans (singleton_subset_iff.mpr x.2)⟩
    rw [hc x, ← e]
    exact mem_bd.mpr ⟨_, pull_compactSupport hmem, by rw [cochainComplex.d_pull, ep, map_sub]⟩
  constructor
  · rintro x hx a ha ⟨b, hb, eb⟩
    apply zero_ne_one (α := ℚ)
    apply (gen ⟨x,hx⟩ _ (pull_compactSupport (ha.within hx))
      (by rw [cochainComplex.d_pull, ha.closed, map_zero])).unique
    · exact ⟨_, pull_compactSupport hb, by rw [zero_smul, sub_zero, cochainComplex.d_pull, eb]⟩
    · simpa only [one_smul, compactSupport] using mem_bd.mp (compare ⟨x,hx⟩ a ha)
  · intro x y hx hy a b ha hb
    apply transfer (((Ac.spread X).subspace U).sub_mem (ha.within hx) (hb.within hy))
    have h := (bd U).sub_mem
      ((bd U).add_mem (compare ⟨x,hx⟩ a ha) (mem_bd.mpr (move ⟨x,hx⟩ ⟨y,hy⟩)))
      (compare ⟨y,hy⟩ b hb)
    rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right, ← map_sub] at h
  · intro x hx a ha z hz hd
    obtain ⟨q, hq, -⟩ := gen ⟨x,hx⟩ _ (pull_compactSupport hz) (by rw [cochainComplex.d_pull, hd, map_zero])
    refine ⟨q, transfer (((Ac.spread X).subspace U).sub_mem hz
      (((Ac.spread X).subspace U).smul_mem q (ha.within hx))) ?_⟩
    have h := (bd U).sub_mem (mem_bd.mpr hq)
      ((bd U).smul_mem q (compare ⟨x,hx⟩ a ha))
    rw [map_sub, map_smul]
    rwa [smul_sub, sub_sub_sub_cancel_right] at h

end Yamabe.Cohomology.AlexanderSpanier.TraceAtlas

end

end

end OAI
