module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormD
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtHomotopy

/-! # Homotopy operators on smooth forms

`Cylinder U V a b f` asserts validity of a smooth homotopy `f : ℝ × X → Y`.
We construct the transgression operator `K` on forms along a cylinder.
The homotopy formula is `K_d`.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {Z : Type*} [TopologicalSpace Z] [Plots Z]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Plots F] [IsSmoothModel F]

/-- Smooth map from an interval times `U` into `V`. -/
@[expose] def Cylinder (U : Opens X) (V : Opens Y) (a b : ℝ) (f : ℝ × X → Y) : Prop :=
  ∀ ⦃t⦄, t ∈ uIcc a b → ∀ ⦃x⦄, x ∈ U → Tests V f (t,x)

namespace Cylinder

open Form

variable {U : Opens X} {V : Opens Y} {a b t : ℝ} {f : ℝ × X → Y}
    (h : Cylinder U V a b f)
include h

lemma smoothOn (ht : t ∈ uIcc a b) : SmoothOn (fun x => f (t,x)) U :=
  fun _ hx => (h ht hx).smoothAt.comp (regAt_const.prodMk regAt_id)

lemma mapsTo (ht : t ∈ uIcc a b) : MapsTo (fun x => f (t,x)) U V :=
  fun _ hx => (h ht hx).mem

@[expose] def atTime (ht : t ∈ uIcc a b) : Form Y V →ₐ[ℂ] Form X U :=
  pull _ (h.smoothOn ht) (h.mapsTo ht)

lemma pre {W : Opens Z} {g : Z → X} (hg : SmoothOn g W) (mg : MapsTo g W U) :
    Cylinder W V a b (f ∘ Prod.map id g) :=
  fun t ht z hz => (h ht (mg hz)).comp (s:=(t,z)) (g:=Prod.map id g)
    (regAt_fst.prodMk ((hg hz).comp regAt_snd))

lemma post {W : Opens Z} {g : Y → Z} (hg : SmoothOn g V) (mg : MapsTo g V W) :
    Cylinder U W a b (g ∘ f) :=
  fun _ ht _ hx => (h ht hx).map hg mg

lemma tests {p : Z → X} {z : Z} (hp : Tests U p z) (ht : t ∈ uIcc a b) :
    Tests V (f ∘ Prod.map id p) (t,z) :=
  (h ht hp.mem).comp (s:=(t,z)) (g:=Prod.map id p)
    (regAt_fst.prodMk (hp.smoothAt.comp regAt_snd))

variable (α : Form Y V) {p : E → X} {x : E}

lemma contDiffAt_eval (hp : Tests U p x) :
    ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (α.eval (f ∘ Prod.map id p)) (t,x) :=
  fun _ ht => α.contDiffAt_eval (h.tests hp ht)

private lemma transgress_comp {q : F → X} {g : E → F}
    (hq : Tests U q (g x)) (hg : SmoothAt g x) :
    Ext.transgress a b (α.eval (f ∘ Prod.map id (q ∘ g))) x =
      Ext.pull (fderiv ℝ g x) (Ext.transgress a b (α.eval (f ∘ Prod.map id q)) (g x)) := by
  refine Ext.transgress_pull _ (h.contDiffAt_eval α hq) fun t ht => ?_
  have e := α.eval_comp (f:=Prod.map id g) (t:=(t,x)) (h.tests hq ht)
    (regAt_fst.prodMk (hg.comp regAt_snd))
  rw [((hasFDerivAt_id t).prodMap (t,x) hg.differentiableAt.hasFDerivAt).fderiv] at e
  exact e

private def op : Form X U :=
  ofEval (fun _ p => Ext.transgress a b (α.eval (f ∘ Prod.map id p)))
    { smooth := fun hp => Ext.contDiffAt_transgress (h.contDiffAt_eval α hp)
      comp := h.transgress_comp α
      congr := by
        intro _ _ _ x _ he
        refine Ext.transgress_congr fun t _ => α.eval_congr ?_
        filter_upwards [he.comp_tendsto (continuousAt_snd (p:=(t,x)))] with ⟨s,y⟩ hy
        exact congrArg (fun z => f (s,z)) hy }

private lemma eval_op (hp : Tests U p x) :
    (h.op α).eval p x = Ext.transgress a b (α.eval (f ∘ Prod.map id p)) x := by
  obtain ⟨_,q,g,hq,hg,rfl⟩ := hp.factor
  rw [eval_comp _ hq hg, op, eval_ofEval _ _ hq, h.transgress_comp α hq hg]

/-- Homotopy operator by integrating along the interval. -/
def K : Form Y V →ₗ[ℂ] Form X U where
  toFun := h.op
  map_add' α β := by
    ext _ _ _ hp
    simp only [eval_add, eval_op _ _ hp, Ext.transgress, map_add]
    exact intervalIntegral.integral_add
      (Ext.intervalIntegrable_coeffDt (h.contDiffAt_eval α hp))
      (Ext.intervalIntegrable_coeffDt (h.contDiffAt_eval β hp))
  map_smul' c α := by
    ext _ _ _ hp
    simp only [eval_smul, eval_op _ _ hp, Ext.transgress, RingHom.id_apply, map_smul]
    exact intervalIntegral.integral_smul _ _

lemma eval_K (hp : Tests U p x) :
    (h.K α).eval p x = Ext.transgress a b (α.eval (f ∘ Prod.map id p)) x :=
  h.eval_op α hp

lemma hasDeg_K {α : Form Y V} {i : ℤ} (hα : α.HasDeg i) :
    (h.K α).HasDeg (i-1) := by
  refine hasDeg_of_eval fun _ _ _ hp => ?_
  rw [eval_K _ _ hp]
  exact Ext.hasDeg_transgress (h.contDiffAt_eval α hp) (fun _ _ => hα.eval _ _)

lemma eval_atTime (hp : Tests U p x) (ht : t ∈ uIcc a b) :
    (h.atTime ht α).eval p x = Ext.slice (α.eval (f ∘ Prod.map id p) (t,x)) := by
  rw [atTime, eval_pull hp]
  have e := α.eval_comp (f:=Prod.mk t) (h.tests hp ht) (regAt_const.prodMk regAt_id)
  rw [(hasFDerivAt_prodMk_right t x).fderiv] at e
  exact e

/-- Homotopy formula. -/
theorem K_d :
    h.K (d α) + d (h.K α) =
      h.atTime right_mem_uIcc α - h.atTime left_mem_uIcc α := by
  ext _ _ _ hp
  rw [eval_add, eval_K _ _ hp, eval_d _ hp, eval_sub, eval_atTime _ _ hp, eval_atTime _ _ hp,
    ← Ext.transgress_d (h.contDiffAt_eval α hp)]
  exact congrArg₂ _ (Ext.transgress_congr fun _ ht => α.eval_d (h.tests hp ht))
    (Ext.d_congr (hp.eventually.mono fun _ hx => h.eval_K α hx))

lemma K_pre {W : Opens Z} {g : Z → X} (hg : SmoothOn g W) (mg : MapsTo g W U) :
    (h.pre hg mg).K α = pull g hg mg (h.K α) := by
  ext _ _ _ hp
  rw [eval_K _ _ hp, eval_pull hp, eval_K _ _ (hp.map hg mg)]
  rfl

lemma K_post {W : Opens Z} {g : Y → Z} (hg : SmoothOn g V) (mg : MapsTo g V W)
    (β : Form Z W) : (h.post hg mg).K β = h.K (pull g hg mg β) := by
  ext _ _ _ hp
  rw [eval_K _ _ hp, eval_K _ _ hp]
  exact Ext.transgress_congr fun _ ht => (eval_pull (h.tests hp ht)).symm

end Cylinder
end OAI.NumberTheory.Transcendence.Analytic
