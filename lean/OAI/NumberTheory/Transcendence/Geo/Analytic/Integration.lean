module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SimplexStokes
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath
import Mathlib.Topology.Metrizable.Urysohn
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-!
# Cochains from integration

* `Betti.smoothCochain`, `Betti.restrictSmooth`.
* `Analytic.Form.integralCochain`, `Analytic.Form.integralClass`.
* Relative versions (fiber): `Betti.relRestrictSmooth`, `Analytic.Form.relIntegralClass` etc.
* Restriction in diagrams: `Betti.viaRestrictSmooth F A` for `F` into plot spaces.
  You may want `attribute [local implicit_reducible] Functor.comp`.
* Formulas to evaluate such periods on paths. In fact, a singular cohomology
  class restricting to a given smooth singular cohomology class has a
  representative restricting *at cochain level* to the given representative.
  See e.g. `Betti.exists_integral_rep`.

No degree restriction on input forms: we integrate the component in
the matching degree. Work with any plot spaces unless noted.
-/

@[expose] public section
noncomputable section
open CategoryTheory Simplicial Function Set TopologicalSpace

namespace OAI.NumberTheory.Transcendence

namespace Analytic

variable (X : Type*) [TopologicalSpace X] [Plots X] [CManifold X]

lemma CManifold.secondCountable_of_lindelof [LindelofSpace X] :
    SecondCountableTopology X := by
  choose e he using fun x : X => hasDim_cdim x
  obtain ⟨r,hr,hs⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source) (fun x _ => mem_iUnion.mpr ⟨x,he x⟩)
  have := hr.to_subtype
  have : ∀ x : r, SecondCountableTopology (e x).source :=
    fun x => (e x).toOpenPartialHomeomorph.toHomeomorphSourceTarget.isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (fun x : r => (e x).open_source)
  simpa only [iUnion_subtype] using eq_univ_of_univ_subset hs

lemma CManifold.metrizableSpace_of_lindelof [LindelofSpace X] [T2Space X] :
    MetrizableSpace X := by
  have := HasBump.locallyCompactSpace X
  have := secondCountable_of_lindelof X
  infer_instance

end Analytic

/-- Adjust representative to have a specific image cochain. -/
lemma Cx.Hom.exists_rep_with_image {X : Cx} {Y : Cx} (f : X ⟶ₖ Y) (hs : ∀ n, Surjective (f.f n))
    {i : ℤ} {a : X.H i} {b : Y.E i} (hb : Y.Cycle b) (h : f.H i a = Y.cl b) :
    ∃ c, X.Cycle c ∧ X.cl c = a ∧ f.f i c = b := by
  obtain ⟨c,hc,rfl⟩ := cl_surj a
  rw [f.H_cl hc] at h
  obtain ⟨y,ey⟩ := ((cl_eq_cl hb (hc.map f)).mp h.symm).exists_d_eq (sub_add_cancel i 1)
  obtain ⟨x,rfl⟩ := hs _ y
  refine ⟨X.d (sub_add_cancel i 1) x + c, (cycle_d _ _).add hc, ?_, ?_⟩
  · rw [cl_add (cycle_d _ _) hc, cl_d, zero_add]
  · rw [map_add, ← f.comm, ey, sub_add_cancel]

open Analytic

namespace Betti

variable (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]
  {i : ℤ} {n : ℕ}

/-- Smooth singular cochain complex. -/
abbrev smoothCochain := SS.cochain A (smoothSing X)

/-- Restrict singular cochains to smooth singular cochains. -/
abbrev restrictSmooth : cochain A X ⟶ₖ smoothCochain A X :=
  Test.pull A (Test.incl (smoothTest X))

lemma restrictSmooth_surjective (i : ℤ) : Surjective ((restrictSmooth A X).f i) :=
  Test.pull_surjective _ injective_id

variable {X} (f : C(X,Y)) (hf : ∀ x, SmoothAt f x)

/-- Pullback of smooth singular cochains. -/
abbrev smoothPull : smoothCochain A Y ⟶ₖ smoothCochain A X :=
  Test.pull A (smoothMap f hf)

lemma restrictSmooth_pull :
    (restrictSmooth A X).comp (pull A f) =
      (smoothPull A f hf).comp (restrictSmooth A Y) := by
  simp only [restrictSmooth, smoothPull, Test.pull, pull, ← SS.pull_comp]
  rfl

variable {A} {B : Type} [AddCommGroup B]

lemma restrictSmooth_post (φ : A →+ B) :
    (restrictSmooth B X).comp (post X φ) =
      (SS.post (smoothSing X) φ).comp (restrictSmooth A X) := rfl

lemma eval_restrictSmooth (h : (n : ℤ) = i) (c : (cochain A X).E i)
    (s : (smoothSing X) _⦋n⦌) :
    SS.eval n h ((restrictSmooth A X).f i c) s = eval n h c s.val :=
  SS.eval_pull ..

variable (R : Type*) [Ring R] [Module R A]

lemma restrictSmooth_linear : (restrictSmooth A X).Linear R := SS.pull_linear R _

lemma smoothPull_linear : (smoothPull A f hf).Linear R := SS.pull_linear R _

end Betti

open Betti

namespace Analytic.Form

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {i j : ℤ} {n : ℕ}

/-- Smooth singular cochain associated to a form. -/
def integralCochain : (i : ℤ) → Form X →ₗ[ℂ] (smoothCochain ℂ X).E i
  | .ofNat n => LinearMap.pi (fun s : (smoothSing X) _⦋n⦌ => integrate s)
  | .negSucc _ => 0

lemma eval_integralCochain (h : (n : ℤ) = i) (α : Form X) (s : (smoothSing X) _⦋n⦌) :
    SS.eval n h (integralCochain i α) s = integrate s α := by
  subst i
  rfl

lemma d_integralCochain (h : i + 1 = j) (α : Form X) :
    (smoothCochain ℂ X).d h (integralCochain i α) = integralCochain j (d α) := by
  cases i with
  | ofNat n =>
    refine SS.ext (n+1) h fun s => ?_
    rw [SS.eval_d]
    simp [eval_integralCochain, integrate_d, altSum]
  | negSucc n =>
    cases n with
    | zero =>
      subst j
      refine SS.ext 0 (by decide) fun s => ?_
      rw [eval_integralCochain, integrate_zero_dim, value_d]
      rfl
    | succ n => exact (SS.isGE j (by omega)).allEq _ _

lemma cycle_integralCochain (i) {α : Form X} (h : d α = 0) :
    (smoothCochain ℂ X).Cycle (integralCochain i α) := by
  rw [Cx.Cycle, d_integralCochain, h, map_zero]

lemma integralCochain_proj (i j : ℤ) (α : Form X) :
    integralCochain i (proj j α) = if j = i then integralCochain i α else 0 := by
  cases i with
  | ofNat n =>
    refine SS.ext n (by rfl) fun s => ?_
    rw [eval_integralCochain, integrate_proj]
    change (if j = Int.ofNat n then _ else _) = _
    split
    · rw [eval_integralCochain]
    · rw [map_zero, Pi.zero_apply]
  | negSucc => exact Subsingleton.elim ..

@[simp]
lemma integralCochain_proj_self (i) (α : Form X) :
    integralCochain i (proj i α) = integralCochain i α := by
  rw [integralCochain_proj, ite_eq_left rfl]

lemma smoothPull_integralCochain (f : C(X,Y)) (hf : ∀ x, SmoothAt f x) (i) (α : Form Y) :
    (smoothPull ℂ f hf).f i (integralCochain i α) =
      integralCochain i (pullGlobal f hf α) := by
  cases i with
  | ofNat n => exact SS.ext n rfl (fun s => integrate_smoothMap s f hf α)
  | negSucc => exact Subsingleton.elim ..

lemma integralCochain_bar (i) (α : Form X) :
    integralCochain i (bar α) =
      (SS.post (smoothSing X) (starRingEnd ℂ).toAddMonoidHom).f i (integralCochain i α) := by
  cases i with
  | ofNat n => exact SS.ext n rfl (fun s => integrate_bar s α)
  | negSucc => exact Subsingleton.elim ..

lemma integralCochain_const (a : ℂ) :
    integralCochain 0 (a • (1 : Form X)) = SS.aug (smoothSing X) a := by
  refine SS.ext 0 (by rfl) fun s => ?_
  rw [eval_integralCochain, integrate_zero_dim, value_smul, value_one (by trivial), mul_one, SS.eval_aug]

lemma res_integralCochain_zero (i) {α : Form X} {U : Set X}
    (h : ∀ x ∈ U, α.ZeroAt x) :
    (Test.res (X := smoothTest X) U).f i (integralCochain i α) = 0 := by
  cases i with
  | ofNat n =>
    exact (Test.res_zero_iff n (by rfl) _).mpr
      (fun s hs => integrate_zero_of s (fun x => h _ (hs x)))
  | negSucc => exact Subsingleton.elim ..

/-- Smooth singular class of a closed form in degree i (junk if not closed). -/
def integralClass (i) (α : Form X) : (smoothCochain ℂ X).H i :=
  (smoothCochain ℂ X).cl (integralCochain i α)

@[simp] lemma integralClass_zero (i) : integralClass i (0 : Form X) = 0 := by
  rw [integralClass, map_zero, Cx.cl_zero]

@[simp] lemma integralClass_d (i) (α : Form X) : integralClass i (d α) = 0 := by
  rw [integralClass, ← d_integralCochain (sub_add_cancel i 1), Cx.cl_d]

lemma integralClass_add (i) {α β : Form X} (h : d α = 0) (g : d β = 0) :
    integralClass i (α + β) = integralClass i α + integralClass i β := by
  rw [integralClass, map_add]
  exact Cx.cl_add (cycle_integralCochain _ h) (cycle_integralCochain _ g)

lemma integralClass_sub (i) {α β : Form X} (h : d α = 0) (g : d β = 0) :
    integralClass i (α - β) = integralClass i α - integralClass i β := by
  rw [integralClass, map_sub]
  exact Cx.cl_sub (cycle_integralCochain _ h) (cycle_integralCochain _ g)

lemma integralClass_smul (i) {α : Form X} (h : d α = 0) (c : ℂ) :
    integralClass i (c • α) = c • integralClass i α := by
  rw [integralClass, map_smul]
  exact Cx.cl_smul _ (cycle_integralCochain _ h)

@[simp]
lemma integralClass_proj_self (i) (α : Form X) :
    integralClass i (proj i α) = integralClass i α := by
  rw [integralClass, integralClass, integralCochain_proj_self]

lemma integralClass_bar (i) {α : Form X} (h : d α = 0) :
    integralClass i (bar α) =
      (SS.post (smoothSing X) (starRingEnd ℂ).toAddMonoidHom).H i (integralClass i α) := by
  rw [integralClass, integralClass, Cx.Hom.H_cl _ (cycle_integralCochain _ h), integralCochain_bar]

lemma smoothPull_integralClass (f : C(X,Y)) (hf : ∀ x, SmoothAt f x) (i)
    {α : Form Y} (h : d α = 0) :
    (smoothPull ℂ f hf).H i (integralClass i α) = integralClass i (pullGlobal f hf α) := by
  rw [integralClass, integralClass, Cx.Hom.H_cl _ (cycle_integralCochain _ h),
    smoothPull_integralCochain]

end Analytic.Form

/-! ## Relative version -/

section Relative
variable {X D : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace D] [Plots D]

open Cx.fiber

namespace Betti

variable (A : Type) [AddCommGroup A] (f : C(D,X)) (hf : ∀ x, SmoothAt f x)

/-- Relative smooth singular cochain complex. -/
abbrev relSmoothCochain := Cx.fiber (smoothPull A f hf)

/-- Restriction from singular cochains to smooth singular cochains (relative). -/
abbrev relRestrictSmooth : relCochain A f ⟶ₖ relSmoothCochain A f hf :=
  Cx.fiber.map _ _ (restrictSmooth_pull A f hf).symm

lemma relRestrictSmooth_surjective (i) :
    Surjective ((relRestrictSmooth A f hf).f i) := fun c => by
  obtain ⟨x,hx⟩ := restrictSmooth_surjective A X _ (fst c)
  obtain ⟨y,hy⟩ := restrictSmooth_surjective A D _ (snd c)
  exact ⟨mk x y, Cx.fiber.ext hx hy⟩

variable {A}

lemma relRestrictSmooth_linear (R : Type*) [Ring R] [Module R A] :
    (relRestrictSmooth A f hf).Linear R :=
  linear_map _ _ _ (restrictSmooth_linear R) (restrictSmooth_linear R)

end Betti

namespace Analytic.Form

variable (f : C(D,X)) (hf : ∀ x, SmoothAt f x)

/-- Cochain given by integration, in the fiber model of relative cohomology. -/
def relIntegralCochain (i) (α : Form X) (β : Form D) : (relSmoothCochain ℂ f hf).E i :=
  mk (integralCochain i α) (integralCochain (i-1) β)

lemma relIntegralCochain_zero (i) :
    relIntegralCochain f hf i 0 0 = 0 := by
  simp only [relIntegralCochain, map_zero]; rfl

lemma relIntegralCochain_add (i) (α α' : Form X) (β β' : Form D) :
    relIntegralCochain f hf i (α + α') (β + β') =
      relIntegralCochain f hf i α β + relIntegralCochain f hf i α' β' := by
  simp only [relIntegralCochain, map_add]; rfl

lemma relIntegralCochain_smul (i) (c : ℂ) (α : Form X) (β : Form D) :
    relIntegralCochain f hf i (c • α) (c • β) = c • relIntegralCochain f hf i α β := by
  simp only [relIntegralCochain, map_smul]; rfl

lemma d_relIntegralCochain {i j : ℤ} (h : i + 1 = j) (α : Form X) (β : Form D) :
    (relSmoothCochain ℂ f hf).d h (relIntegralCochain f hf i α β) =
      relIntegralCochain f hf j (d α) (pullGlobal f hf α - d β) := by
  obtain rfl : i = j-1 := by omega
  rw [relIntegralCochain, relIntegralCochain]
  refine Cx.fiber.ext ?_ ?_
  · rw [fst_d, fst_mk, d_integralCochain, fst_mk]
  · rw [snd_d, fst_mk, snd_mk, snd_mk, d_integralCochain, Cx.reindex_refl,
      smoothPull_integralCochain, map_sub]

/-- Relative integration class (requires closedness of the pair to be meaningful). -/
def relIntegralClass (i) (α : Form X) (β : Form D) : (relSmoothCochain ℂ f hf).H i :=
  (relSmoothCochain ℂ f hf).cl (relIntegralCochain f hf i α β)

@[simp]
lemma relIntegralClass_zero (i) : relIntegralClass f hf i 0 0 = 0 := by
  rw [relIntegralClass, relIntegralCochain_zero, Cx.cl_zero]

@[simp]
lemma relIntegralClass_d (i) (α : Form X) (β : Form D) :
    relIntegralClass f hf i (d α) (pullGlobal f hf α - d β) = 0 := by
  rw [relIntegralClass, ← d_relIntegralCochain _ _ (sub_add_cancel i 1), Cx.cl_d]

variable {f hf} {α α' : Form X} {β β' : Form D}

lemma cycle_relIntegralCochain (i) (h : d α = 0) (g : pullGlobal f hf α = d β) :
    (relSmoothCochain ℂ f hf).Cycle (relIntegralCochain f hf i α β) := by
  rw [Cx.Cycle, d_relIntegralCochain, h, g, sub_self, relIntegralCochain_zero]

lemma relIntegralClass_add (i) (h : d α = 0) (g : pullGlobal f hf α = d β)
    (h' : d α' = 0) (g' : pullGlobal f hf α' = d β') :
    relIntegralClass f hf i (α + α') (β + β') =
      relIntegralClass f hf i α β + relIntegralClass f hf i α' β' := by
  rw [relIntegralClass, relIntegralCochain_add]
  exact Cx.cl_add (cycle_relIntegralCochain _ h g) (cycle_relIntegralCochain _ h' g')

lemma relIntegralClass_smul (i) (h : d α = 0) (g : pullGlobal f hf α = d β) (c : ℂ) :
    relIntegralClass f hf i (c • α) (c • β) = c • relIntegralClass f hf i α β := by
  rw [relIntegralClass, relIntegralCochain_smul]
  exact Cx.cl_smul _ (cycle_relIntegralCochain _ h g)

lemma proj_relIntegralClass (i) (h : d α = 0) (g : pullGlobal f hf α = d β) :
    (π (smoothPull ℂ f hf)).H i (relIntegralClass f hf i α β) = integralClass i α := by
  rw [relIntegralClass, Cx.Hom.H_cl _ (cycle_relIntegralCochain _ h g)]
  rfl

end Analytic.Form

namespace Betti

open Analytic.Form

variable {i : ℤ} {α : Form X} {β : Form D} {f : C(D,X)} {hf : ∀ x, SmoothAt f x}

lemma exists_integral_rep (h : d α = 0) {a : cohom ℂ X i}
    (e : (restrictSmooth ℂ X).H i a = integralClass i α) :
    ∃ c, (cochain ℂ X).Cycle c ∧ (cochain ℂ X).cl c = a ∧
      (restrictSmooth ℂ X).f i c = integralCochain i α :=
  Cx.Hom.exists_rep_with_image _ (restrictSmooth_surjective _ _) (cycle_integralCochain _ h) e

lemma exists_relIntegral_rep (h : d α = 0) (g : pullGlobal f hf α = d β) {a : relCohom ℂ f i}
    (e : (relRestrictSmooth ℂ f hf).H i a = relIntegralClass f hf i α β) :
    ∃ c, (relCochain ℂ f).Cycle c ∧ (relCochain ℂ f).cl c = a ∧
      (restrictSmooth ℂ X).f i (fst c) = integralCochain i α ∧
      (restrictSmooth ℂ D).f (i-1) (snd c) = integralCochain (i-1) β := by
  simpa only [Cx.fiber.ext_iff] using!
    Cx.Hom.exists_rep_with_image _ (relRestrictSmooth_surjective _ _ _)
      (cycle_relIntegralCochain _ h g) e

lemma eval_of_integral {c : (cochain ℂ X).E i}
    (e : (restrictSmooth ℂ X).f i c = integralCochain i α)
    {n : ℕ} (hn : (n : ℤ) = i) {s : C(simplex n,X)} (hs : SmoothSimplex s) :
    eval n hn c s = integrate (n := n) ⟨s,hs⟩ α := by
  rw [← eval_integralCochain hn, ← e, eval_restrictSmooth]

end Betti

end Relative

/-! ## Evaluations in low degrees -/

namespace Betti

open Analytic.Form

variable {X : Type} [TopologicalSpace X] [Plots X] {α : Form X}

lemma evalZero_of_integral {c : (cochain ℂ X).E 0}
    (e : (restrictSmooth ℂ X).f 0 c = integralCochain 0 α) (x : X) :
    evalZero c x = α.value x := by
  rw [evalZero_apply, eval_of_integral e _ (show SmoothSimplex (point x) from .const ..),
    integrate_zero_dim]
  rfl

lemma value_of_integral {a : cohom ℂ X 0} (h : d α = 0)
    (e : (restrictSmooth ℂ X).H 0 a = integralClass 0 α) (x : X) :
    value x a = α.value x := by
  obtain ⟨c,hc,rfl,ec⟩ := exists_integral_rep h e
  rw [value_cl _ hc, evalZero_of_integral ec]

lemma interval_eq_times (z : simplex 1) : (interval z : ℝ) = times z 0 := by
  change z.val 1 = _
  simp [times, Finset.sum_filter, Fin.sum_univ_succ]

variable {x y : X} {F : ℝ → X}

lemma smoothSimplex_edge (p : Path x y) (hf : SmoothOn F (Icc 0 1))
    (hp : ∀ t : unitInterval, F t = p t) : SmoothSimplex (edge p) := by
  let l : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine SmoothSimplex.mk (F ∘ l) (fun z => ?_) (fun z => ?_)
  · have hl : l (times z) ∈ Icc (0 : ℝ) 1 := (times_mem z).2 0
    exact (hf hl).comp (smoothAt_clm _)
  · change F (times z 0) = _
    rw [← interval_eq_times, hp, edge_apply]

lemma pathEval_of_integral {c : (cochain ℂ X).E 1}
    (e : (restrictSmooth ℂ X).f 1 c = integralCochain 1 α)
    (p : Path x y) (hf : SmoothOn F (Icc 0 1)) (hp : ∀ t : unitInterval, F t = p t) :
    pathEval p c = ∫ u in 0..1, Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval F u) := by
  rw [pathEval_apply, eval_of_integral e _ (smoothSimplex_edge p hf hp), integrate_one_dim _ _ hf]
  intro z
  change F (times z 0) = edge p z
  rw [← interval_eq_times, hp, edge_apply]

lemma loopValue_of_integral {a : cohom ℂ X 1} (h : d α = 0)
    (e : (restrictSmooth ℂ X).H 1 a = integralClass 1 α)
    (p : Path x x) (hf : SmoothOn F (Icc 0 1)) (hp : ∀ t : unitInterval, F t = p t) :
    loopValue p a = ∫ u in 0..1, Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval F u) := by
  obtain ⟨c,hc,rfl,ec⟩ := exists_integral_rep h e
  rw [loopValue_cl p hc, pathEval_of_integral ec p hf hp]

lemma relValue_of_integral {D : Type} [TopologicalSpace D] [Plots D]
    {f : C(D,X)} {hs : ∀ x, SmoothAt f x} {β : Form D} {a : relCohom ℂ f 1}
    (h : d α = 0) (g : pullGlobal f hs α = d β)
    (e : (relRestrictSmooth ℂ f hs).H 1 a = relIntegralClass f hs 1 α β)
    {x y : D} (p : Path (f x) (f y)) (hf : SmoothOn F (Icc 0 1)) (hp : ∀ t : unitInterval, F t = p t) :
    relValue f p a = (∫ u in 0..1, Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval F u)) +
      β.value x - β.value y := by
  obtain ⟨c,hc,rfl,e₁,e₂⟩ := exists_relIntegral_rep h g e
  change (restrictSmooth ℂ D).f 0 (relCorrection f c) = integralCochain 0 β at e₂
  rw [relValue_cl p hc, pathEval_of_integral e₁ p hf hp,
    evalZero_of_integral e₂, evalZero_of_integral e₂]

end Betti

/-! ## Restriction in diagrams -/

namespace Betti

variable {C : Type*} [Category* C] {k : Reg} (F : C ⥤ PlotCat.{0} k)
  (A : Type) [AddCommGroup A]

/-- Smooth singular simplices in a diagram. -/
abbrev smoothSingDiagram : C ⥤ SSet.{0} :=
  F ⋙ PlotCat.smoothTest k ⋙ Test.simplices

lemma smoothSingDiagram_obj (X : C) :
    (smoothSingDiagram F).obj X = smoothSing (F.obj X) := rfl

lemma smoothSingDiagram_map {X Y : C} (f : X ⟶ Y) :
    (smoothSingDiagram F).map f =
      (smoothMap (F.map f).toContinuousMap (fun x => ((F.map f).regAt x).smoothAt)).app := rfl

/-- Inclusion on simplices. -/
abbrev smoothSingIncl :
    smoothSingDiagram F ⟶ singDiagram (F ⋙ PlotCat.forgetTop k) where
  app X := (smoothTest (F.obj X)).run
  naturality _ _ _ := rfl

/-- Smooth singular cochains in a diagram. -/
abbrev smoothVia : Cᵒᵖ ⥤ Cx.{0} :=
  SS.via (smoothSingDiagram F) A

lemma smoothVia_obj (X : Cᵒᵖ) :
    (smoothVia F A).obj X = smoothCochain A (F.obj X.unop) := rfl

lemma smoothVia_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (smoothVia F A).map f = smoothPull A (F.map f.unop).toContinuousMap
      (fun x => ((F.map f.unop).regAt x).smoothAt) := rfl

/-- Restriction from all simplices to smooth ones, in diagrams. -/
abbrev viaRestrictSmooth :
    Cx.NatX (via (F ⋙ PlotCat.forgetTop k) A) (smoothVia F A) :=
  SS.viaPull A (smoothSingIncl F)

lemma viaRestrictSmooth_app (X : Cᵒᵖ) :
    (viaRestrictSmooth F A).app X = restrictSmooth A (F.obj X.unop) := rfl

lemma viaRestrictSmooth_linear (R : Type*) [Ring R] [Module R A] :
    (viaRestrictSmooth F A).Linear R :=
  SS.viaPull_linear R _

variable {A} in
lemma viaRestrictSmooth_post {B : Type} [AddCommGroup B] (φ : A →+ B) :
    (viaRestrictSmooth F B).comp (viaPost _ φ) =
      (SS.viaPost _ φ).comp (viaRestrictSmooth F A) := rfl

variable {F} {G H : C ⥤ PlotCat.{0} k}

abbrev smoothSingDiagramMap (f : F ⟶ G) :
    smoothSingDiagram F ⟶ smoothSingDiagram G :=
  Functor.whiskerRight f _

/-- Pullback along a natural transformation of plots. -/
abbrev smoothViaPull (f : F ⟶ G) :
    Cx.NatX (smoothVia G A) (smoothVia F A) :=
  SS.viaPull A (smoothSingDiagramMap f)

lemma smoothViaPull_app (f : F ⟶ G) (X : Cᵒᵖ) :
    (smoothViaPull A f).app X = smoothPull A (f.app X.unop).toContinuousMap
      (fun x => ((f.app X.unop).regAt x).smoothAt) := rfl

lemma viaRestrictSmooth_pull (f : F ⟶ G) :
    (viaRestrictSmooth F A).comp (viaPull A (Functor.whiskerRight f _)) =
      (smoothViaPull A f).comp (viaRestrictSmooth G A) :=
  Cx.NatX.ext fun X => restrictSmooth_pull A (f.app X.unop).toContinuousMap
    (fun x => ((f.app X.unop).regAt x).smoothAt)

lemma smoothViaPull_id :
    smoothViaPull A (𝟙 F) = Cx.NatX.id _ := by
  simp [smoothViaPull, smoothSingDiagramMap]

lemma smoothViaPull_comp (f : F ⟶ G) (g : G ⟶ H) :
    smoothViaPull A (f ≫ g) = (smoothViaPull A f).comp (smoothViaPull A g) := by
  simp [smoothViaPull, smoothSingDiagramMap]

lemma smoothViaPull_linear (R : Type*) [Ring R] [Module R A] (f : F ⟶ G) :
    (smoothViaPull A f).Linear R :=
  SS.viaPull_linear R _

end Betti

/-! ## Some assembly specs

These are intermediate inputs used in normalizing integration
against rational cohomology.
-/

/-- Rank one in top singular cohomology (for arbitrary field coefficients). -/
def Betti.ManifoldTopRank : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Plots X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] (d : ℕ),
    PureDim X d → ∀ (K : Type) [Field K], Module.finrank K (cohom K X (2 * d)) = 1

/-- The integration class detects exactness. -/
def Analytic.IntegralClassDetects : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [Plots X] [MetrizableSpace X] [CManifold X]
    (i : ℤ) (α : Form X), α.HasDeg i → Form.d α = 0 →
    Form.integralClass i α = 0 → ∃ β : Form X, Form.d β = α

end OAI.NumberTheory.Transcendence
