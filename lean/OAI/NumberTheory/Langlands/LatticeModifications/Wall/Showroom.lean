module

public import OAI.NumberTheory.Langlands.AG.DimensionScene
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Fibers

/-!
Dimension of boxes from Scene counting.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Showroom
open TopologicalSpace Topology

variable {k : Type} [Field k]
variable {T U : Space k}

lemma scene [ChartDimAPI k] (h : PerfectQP T) : Scene T :=
  ⟨h.locallyFiniteExpansion, h.charted.noetherian⟩

lemma retract [ChartDimAPI k] (h : PerfectQP T) {a : U ⟶ T} {b : T ⟶ U} (e : a ≫ b = 𝟙 _) :
    Scene U := by
  have := h.qcSepScheme
  have c : ClosedImm a := .of_comp (g:=b) (by rw [e]; exact .of_isIso _)
    (.of_comp (g:=toPt _) QcSepScheme.separated)
  have := scene h
  have surj : Function.Surjective (ptMap b) := fun x => ⟨ptMap a x, by rw [← ptMap_comp,e,ptMap_id]⟩
  exact ⟨(IntegralMap.locallyFiniteExpansion c.finiteMap.integralMap).comp (Scene.expansion (X:=T)),
    noetherianSpace_of_surjective _ (continuous_ptMap b) surj⟩

variable {ι : Type} {X : ι → Space k} [Finite ι]

def box (s : ∀ i, Set (X i).BasePts) : Set (pi X).BasePts :=
  {x | ∀ i, x i ∈ s i}

lemma kbox [Scene (pi X)] {s : ∀ i, Set (X i).BasePts} (h : ∀ i, KSet (s i)) :
    KSet (box s) := by
  choose t kt e using h
  refine ⟨⋂ i, ptMap (pi.π _ i) ⁻¹' (t i), .iInter (fun i => Scene.preimage _ (kt i)), ?_⟩
  ext x
  simp [box,←e,ptMap_ratPt]
  try rfl

section
variable [Scene (pi X)] [∀ i, Scene (X i)] [SceneAPI k]

lemma cost_box (f : Finset ι) (s : ∀ i, Set (X i).BasePts)
    (h : ∀ i, KSet (s i)) (ne : ∀ i, (s i).Nonempty) (one : ∀ i ∉ f, (s i).Subsingleton) :
    kdim (box s) = ∑ i ∈ f, kdim (s i) := by
  classical
  induction f using Finset.induction_on generalizing s with
  | empty =>
    choose x hx using ne
    let y : (pi X).BasePts := x
    have : box s = {y} :=
      Set.Subset.antisymm
        (fun _ h => funext fun i => one i (by simp) (h i) (hx i))
        (Set.singleton_subset_iff.mpr hx)
    rw [this,kdim_one,Finset.sum_empty]
  | @insert i f hi ih =>
    let p := pi.π X i
    have im : p.app '' box s = s i := by
      ext x
      refine ⟨?_,fun hx => ?_⟩
      · rintro ⟨z,hz,rfl⟩; exact hz i
      · choose y hy using ne
        refine ⟨Function.update y i x, fun j => ?_, by change Function.update y i x i = _; rw [Function.update_self]⟩
        by_cases a : j = i
        · subst j; simpa using hx
        · rw [Function.update_of_ne a]; exact hy j
    rw [Finset.sum_insert hi, (kbox h).count p (∑ j ∈ f, kdim (s j)), im]
    intro x hx
    let t := Function.update s i {x i}
    have e : box s ∩ p.app ⁻¹' {p.app x} = box t := by
      ext y
      constructor
      · intro h j
        by_cases a : j = i
        · subst j; simpa [t] using (show y i = x i from h.2)
        · simpa [t,a] using h.1 j
      · intro h
        have w : y i = x i := by simpa [t] using h i
        refine ⟨fun j => ?_, w⟩
        by_cases a : j = i
        · subst j; rw [w]; exact hx i
        · simpa [t,a] using h j
    rw [e, ih t]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [t, ne_of_mem_of_not_mem hj hi]
    · intro j; by_cases a : j = i
      · subst j; simpa [t] using KSet.one (x i)
      · simpa [t,a] using h j
    · intro j; by_cases a : j = i
      · subst j; simp [t]
      · simpa [t,a] using ne j
    · intro j hj; by_cases a : j = i
      · subst j; simp [t]
      · simpa [t,a] using one j (by simp [a,hj])

end

section
variable [DecidableEq ι]

def row (x : (pi X).BasePts) (i : ι) : X i ⟶ pi X :=
  pi.lift (Function.update (fun j => toPt _ ≫ (ptIso _).hom ≫ ofPoint (x j)) i (𝟙 _))

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite ι] in
lemma row_app (x : (pi X).BasePts) (i : ι) (y : (X i).BasePts) :
    (row x i).app y = Function.update x i y := by
  funext j
  let c : ∀ j, X i ⟶ X j := fun j => toPt _ ≫ (ptIso _).hom ≫ ofPoint (x j)
  change (Function.update c i (𝟙 _) j).app y = _
  by_cases a : j = i
  · subst j; simp
  · rw [Function.update_of_ne a,Function.update_of_ne a]
    simp [c]

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite ι] [DecidableEq ι] in
lemma box_trace (s : ∀ i, Set (X i).BasePts) {z : Set (pi X).Pt} (hz : IsClosed z)
    (hs : box s ⊆ ratPt ⁻¹' z) (f : Finset ι) (x : (pi X).BasePts)
    (hx : ∀ i, ratPt (x i) ∈ closure (ratPt '' s i))
    (h : ∀ i ∉ f, x i ∈ s i) : ratPt x ∈ z := by
  classical
  induction f using Finset.induction_on generalizing x with
  | empty => exact hs (fun i => h _ (by simp))
  | @insert i f hi ih =>
    have q : ratPt (x i) ∈ ptMap (row x i) ⁻¹' z := by
      refine closure_minimal ?_ (hz.preimage (continuous_ptMap _)) (hx i)
      rintro _ ⟨y,hy,rfl⟩
      rw [Set.mem_preimage,ptMap_ratPt,row_app]
      apply ih
      · intro j; by_cases e : j = i
        · subst j; rw [Function.update_self]; exact subset_closure ⟨y,hy,rfl⟩
        · rw [Function.update_of_ne e]; exact hx j
      · intro j hj; by_cases e : j = i
        · subst j; rw [Function.update_self]; exact hy
        · rw [Function.update_of_ne e]; exact h j (by simp [e,hj])
    rwa [Set.mem_preimage, ptMap_ratPt, row_app, Function.update_eq_self] at q

end

lemma show_cost [SceneAPI k] [ChartDimAPI k] {a : pi X ⟶ T} {b : T ⟶ pi X}
    (ct : PerfectQP T) (e : a ≫ b = 𝟙 _)
    {z : Set T.Pt} (hz : IsClosed z) (s : ∀ i, Set (X i).BasePts)
    (ne : ∀ i, (s i).Nonempty)
    (h : ∀ x ∈ box s, ratPt (a.app x) ∈ z) :
    ∑ᶠ i, dimSet (closure (ratPt '' s i)) ≤ dimSet z := by
  classical
  choose x hx using ne
  have := scene ct
  have := retract ct e
  have (i : ι) : Scene (X i) := retract ct (a:=row x i ≫ a) (b:=b ≫ pi.π _ i)
    (by erw [Category.assoc, ← Category.assoc a, e, Category.id_comp, row, pi.lift_π,
      Function.update_self])
  let := Fintype.ofFinite ι
  let t (i : ι) := closure (ratPt '' s i)
  let c (i : ι) := ratPt ⁻¹' t i
  have kt (i : ι) : IsConstructible (t i) := Scene.of_closed isClosed_closure
  have kc (i : ι) : KSet (c i) := ⟨_, kt i, rfl⟩
  have nc (i : ι) : (c i).Nonempty := ⟨x i, subset_closure ⟨_,hx i,rfl⟩⟩
  have inj : Set.InjOn a.app (box c) := by
    rintro u - v - g
    have : (a ≫ b).app u = (a ≫ b).app v := congrArg b.app g
    rwa [e] at this
  rw [finsum_eq_sum_of_fintype, ← kdim_trace (Scene.of_closed hz)]
  calc
    _ = ∑ i, kdim (c i) := Finset.sum_congr rfl fun i _ => (kdim_trace (kt i)).symm
    _ = kdim (a.app '' box c) := by rw [(kbox kc).inj _ inj, cost_box .univ c kc nc (by simp)]
    _ ≤ _ := kdim_mono (by
      rintro _ ⟨y,hy,rfl⟩
      rw [Set.mem_preimage, ← ptMap_ratPt]
      refine box_trace s (hz.preimage (continuous_ptMap a)) ?_ .univ y hy (by simp)
      intro w hw
      rw [Set.mem_preimage,Set.mem_preimage,ptMap_ratPt]
      exact h w hw)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Showroom
