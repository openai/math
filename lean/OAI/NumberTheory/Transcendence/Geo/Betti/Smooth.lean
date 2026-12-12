module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Times
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart

/-!
# Smooth singular simplices

Defined by smooth extension around the ordered simplex. Good as a test
simplicial set for cohomology of complex manifolds (local contraction,
affine subdivision).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti
open Set CategoryTheory Simplicial OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z] {n m : ℕ}

/-- A singular simplex extending to a smooth map on a neighbourhood of
the ordered simplex. -/
def SmoothSimplex (s : C(simplex n, X)) : Prop :=
  ∃ F : (Fin n → ℝ) → X, SmoothOn F (ordered n) ∧ ∀ x, F (times x) = s x

/-- Build a simplex from a (smooth) map of time space. -/
def ofTimes (F : (Fin n → ℝ) → X) (h : SmoothOn F (ordered n)) :
    C(simplex n, X) where
  toFun x := F (times x)
  continuous_toFun := h.continuousOn.comp_continuous continuous_times times_mem

@[simp] lemma ofTimes_apply (F : (Fin n → ℝ) → X) h x :
    ofTimes F h x = F (times x) := rfl

lemma smooth_ofTimes (F : (Fin n → ℝ) → X) h : SmoothSimplex (ofTimes F h) :=
  ⟨F,h,fun _ => rfl⟩

namespace SmoothSimplex
variable {s : C(simplex n, X)}

lemma mk (F : (Fin n → ℝ) → X) (h : ∀ x, SmoothAt F (times x))
    (e : ∀ x, F (times x) = s x) : SmoothSimplex s :=
  ⟨F, by rw [← range_times]; rintro _ ⟨x,rfl⟩; exact h x, e⟩

/-- Chosen extension. -/
def extension (h : SmoothSimplex s) := h.choose

lemma smoothOn_extension (h : SmoothSimplex s) :
    SmoothOn h.extension (ordered n) := h.choose_spec.1

@[simp] lemma extension_times (h : SmoothSimplex s) (x) :
    h.extension (times x) = s x := h.choose_spec.2 x

lemma map (h : SmoothSimplex s)
    (f : X → Y) (hf : ∀ x, SmoothAt f (s x))
    {t : C(simplex n,Y)} (e : ∀ x, f (s x) = t x) : SmoothSimplex t := by
  refine mk (f ∘ h.extension) (fun x => ?_) (by simp [e])
  refine RegAt.comp ?_ (h.smoothOn_extension (times_mem x))
  rw [extension_times]
  exact hf x

lemma comp (h : SmoothSimplex s) (f : C(X,Y)) (hf : ∀ x, SmoothAt f (s x)) :
    SmoothSimplex (f.comp s) :=
  h.map f hf (fun _ => rfl)

lemma prodMk (h : SmoothSimplex s) {t : C(simplex n,Y)} (ht : SmoothSimplex t) :
    SmoothSimplex (s.prodMk t) := by
  refine ⟨fun u => (h.extension u, ht.extension u), fun _ hu =>
    (h.smoothOn_extension hu).prodMk (ht.smoothOn_extension hu), ?_⟩
  intro x; beta_reduce; rw [extension_times, extension_times]; rfl


lemma const (n : ℕ) (x : X) : SmoothSimplex (ContinuousMap.const (simplex n) x) :=
  ⟨fun _ => x, regOn_const, fun _ => rfl⟩

lemma pre_blend (h : SmoothSimplex s) (v : Fin (m+1) → simplex n) :
    SmoothSimplex (s.comp (blend v)) := by
  refine ⟨h.extension ∘ blendTM v,
    fun t ht => (h.smoothOn_extension (blendTM_mem v ht)).comp
      (smoothAt_of_contDiff (contDiff_blendTM v)), ?_⟩
  intro x; rw [Function.comp_apply, ← times_blend, extension_times]; rfl

lemma pre_simplexMap (h : SmoothSimplex s) (f : Fin (m+1) → Fin (n+1)) :
    SmoothSimplex (s.comp (simplexMap f)) := by
  rw [simplexMap_eq_blend]; exact h.pre_blend _

lemma subtype_iff {U : Set X} (hU : IsOpen U) (s : C(simplex n, U)) :
    SmoothSimplex s ↔ SmoothSimplex ((Test.cmVal U).comp s) := by
  constructor
  · intro h
    exact h.comp _ (fun _ => regAt_subtype_val)
  · intro h
    have hne : U.Nonempty := ⟨_, (s (vertex 0)).property⟩
    let e := Chart.subtype U hne
    have hsource : e.source = Subtype.val ⁻¹' U :=
      (Chart.subtype_source U hne).trans (congrArg (Subtype.val ⁻¹' ·) hU.interior_eq)
    have hs (x) : s x ∈ e.source :=
      (congrArg (fun W : Set U => s x ∈ W) hsource).mpr (s x).property
    exact h.map e.symm (fun x => e.symm.smoothAt (e.map_source (hs x))) (fun x => e.left_inv (hs x))

lemma clock_real (b : Fin (n+1) → Fin 2) :
    SmoothSimplex ((Test.cmVal unitInterval).comp (clock b)) :=
  ⟨clockTM b, fun _ _ => smoothAt_of_contDiff (contDiff_clockTM b), clockTM_times b⟩

lemma prism (h : SmoothSimplex s) (b : Fin (n+1) → Fin 2) (F : ℝ × X → Y)
    (hF : ∀ x, SmoothAt F ((clock b x : ℝ), s x))
    {t : C(simplex n,Y)} (e : ∀ x, F ((clock b x : ℝ), s x) = t x) :
    SmoothSimplex t :=
  ((clock_real b).prodMk h).map F hF e

end SmoothSimplex

variable (X)

abbrev smoothPred : Test.Pred X :=
  ⟨SmoothSimplex, fun h f => h.pre_simplexMap f⟩

abbrev smoothTest : Test := (smoothPred X).test

abbrev smoothSing : SSet.{0} := (smoothTest X).K

lemma smoothTest_subdivides : (smoothTest X).Subdivides :=
  fun _ _ _ hs v _ => (Test.Pred.ok_test ..).mpr
    (SmoothSimplex.pre_blend ((Test.Pred.ok_test ..).mp hs) v)

variable {X}

lemma smoothTest_ok (s : C(simplex n, X)) :
    (smoothTest X).OK s ↔ SmoothSimplex s := Test.Pred.ok_test _ _

lemma smoothTest_has (x : X) : (smoothTest X).Has x :=
  (smoothTest_ok _).mpr (.const _ _)

lemma smoothSing_smoothSimplex (s : (smoothSing X) _⦋n⦌) :
    SmoothSimplex s.val := s.property

abbrev smoothMap (f : C(X,Y)) (hf : ∀ x, SmoothAt f x) : smoothTest X ⟶ smoothTest Y :=
  Test.Pred.hom _ _ f (fun _ _ h => SmoothSimplex.comp h _ (fun _ => hf _))

lemma smoothMap_app (f : C(X,Y)) (hf : ∀ x, SmoothAt f x) (s : (smoothSing X) _⦋n⦌) :
    ((smoothMap f hf).app.app _ s).val = f.comp s.val := rfl

lemma smoothMap_id :
    smoothMap (ContinuousMap.id X) (fun _ => regAt_id) = 𝟙 _ :=
  Test.Hom.ext rfl

lemma smoothMap_comp (f : C(X,Y)) (g : C(Y,Z))
    (hf : ∀ x, SmoothAt f x) (hg : ∀ y, SmoothAt g y) :
    smoothMap (g.comp f) (fun _ => (hg _).comp (hf _)) = smoothMap f hf ≫ smoothMap g hg :=
  Test.Hom.ext rfl

/-! ### Local contraction -/

lemma smoothTest_contracts {V U : Set X} {x : X} (hx : x ∈ U)
    (F : ℝ × X → X) (hF : SmoothOn F (unitInterval ×ˢ V))
    (hU : MapsTo F (unitInterval ×ˢ V) U)
    (h0 : ∀ y ∈ V, F (0,y) = y)
    (h1 : ∀ y ∈ V, F (1,y) = x) :
    (smoothTest X).Contracts V U := by
  have vu : V ⊆ U := fun y hy => h0 y hy ▸ hU (x := (0,y)) ⟨unitInterval.zero_mem, hy⟩
  have c : Continuous (fun p : unitInterval × V => F ((p.1 : ℝ), (p.2 : X))) :=
    hF.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨p.1.property,p.2.property⟩)
  let G : C(unitInterval × V, U) :=
    ⟨_, c.subtype_mk (fun p => hU ⟨p.1.property,p.2.property⟩)⟩
  refine ⟨vu, ⟨x,hx⟩, G, smoothTest_has _, fun y => h0 _ y.property,
    fun y => Subtype.ext (h1 _ y.property), ?_⟩
  intro n s h b
  have hs := (smoothTest_ok _).mp ((Test.ok_sub _).mp h)
  exact (Test.ok_sub _).mpr ((smoothTest_ok _).mpr
    (hs.prism b F (fun x => hF ⟨(clock b x).property, (s x).property⟩) (fun _ => rfl)))

lemma smoothTest_chart
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] [IsSmoothModel E]
    {k : Reg} (e : RegChart k X E) {x} (hx : x ∈ e.source)
    {U : Set X} (hU : IsOpen U) (hu : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ (smoothTest X).Contracts V U := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp
    (e.symm.regOn.continuousOn.isOpen_inter_preimage e.symm.open_source hU)
    (e x) ⟨e.map_source hx, by simpa [hx] using hu⟩
  have hcenter := Metric.mem_ball_self (x := e x) hr
  let V := e.source ∩ e ⁻¹' Metric.ball (e x) r
  let line (p : ℝ × E) := (1 - p.1) • p.2 + p.1 • e x
  let G (p : ℝ × X) := line (p.1, e p.2)
  have hG : MapsTo G (unitInterval ×ˢ V) (Metric.ball (e x) r) := by
    intro p hp
    exact convex_ball _ _ hp.2.2 hcenter (sub_nonneg.mpr hp.1.2) hp.1.1 (sub_add_cancel ..)
  refine ⟨V, e.regOn.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨hx,hcenter⟩, smoothTest_contracts hu (e.symm ∘ G) ?_ (fun _ hp => (hball (hG hp)).2) ?_ ?_⟩
  · intro p hp
    refine (e.symm.smoothAt (hball (hG hp)).1).comp ?_
    exact RegAt.comp (g := line) (smoothAt_of_contDiff (by unfold line; fun_prop))
      (regAt_fst.prodMk ((e.smoothAt hp.2.1).comp regAt_snd))
  · intro y hy
    simp [G,line,hy.1]
  · intro y _
    simp [G,line,hx]

variable (X)

lemma smoothTest_local [CManifold X] : (smoothTest X).Local := by
  intro x U hU hu
  obtain ⟨e,hx⟩ := hasDim_cdim (X := X) x
  exact smoothTest_chart e hx hU hu

lemma smoothTest_good [CManifold X] [TopologicalSpace.MetrizableSpace X] :
    (smoothTest X).Good :=
  ⟨inferInstanceAs (TopologicalSpace.MetrizableSpace X), smoothTest_local _, smoothTest_subdivides _⟩

end OAI.NumberTheory.Transcendence.Betti
