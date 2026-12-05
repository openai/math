module

public import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Smooth.Operations
public import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

namespace OAI

/-!
# Exterior derivative: locality and linearity
-/

public section
noncomputable section

open Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X Y E F U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {p q : ℕ} {n : ℕ∞} {s : Set X} {x : X}

open Bundle

variable {α β : Form X V p} {t : Set X}

lemma exteriorDerivativeWithin_def (α : Form X V p) (s : Set X) (x : X) :
    exteriorDerivativeWithin α s x = .alternatizeUncurryFin
      (diffWithin (fun y => Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap (α y)) s x) := rfl

lemma exteriorDerivativeWithin_leaf (α : Form X V p) (s : Set X) (x : X) :
    exteriorDerivativeWithin α s x =
      extDerivWithin
        (fun z =>
          Alternating.pull ((tangentBundle X).frame x (inverseCoord x z)).toContinuousLinearMap (α (inverseCoord x z)))
        (leafTargetOn x s) (coord x x) := rfl

/-- Shorthand for the coordinate expression of a differential form near `x`. -/
abbrev Form.toContinuousMap (α : Form X V p) (x y : X) : Alternating E V p :=
  Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap (α y)

lemma Bundle.smoothSectionWithin_forms_one_iff :
    (forms 1 p).SmoothSectionWithin n α s x ↔ SmoothWithin n (α.toContinuousMap x) s x := .rfl

lemma exteriorDerivativeWithin_eq (α : Form X V p) (s : Set X) (x : X) :
    exteriorDerivativeWithin α s x = .alternatizeUncurryFin (diffWithin (α.toContinuousMap x) s x) := rfl

section Normed

private lemma tangentBundle_normed_aux (x y : E) : (tangentBundle E).frame x y = 1 := by
  simp only [tangentBundle]
  split
  next h =>
    have hd : diff (coord x) y = ContinuousLinearMap.id ℝ E := diff_id y
    have he : h.choose = (1 : E ≃L[ℝ] E) := by
      ext v
      exact DFunLike.congr_fun (h.choose_spec.trans hd) v
    rw [he]; rfl
  · rfl

lemma Form.toContinuousMap_normed (α : Form E V p) (x : E) : α.toContinuousMap x = α := by
  funext y
  rw [toContinuousMap, tangentBundle_normed_aux]
  rfl

lemma Bundle.smoothSectionWithin_forms_normed {α : Form E V p} {s : Set E} {x : E} :
    (forms 1 p).SmoothSectionWithin n α s x ↔ SmoothWithin n α s x := by
  rw [smoothSectionWithin_forms_one_iff, Form.toContinuousMap_normed]

lemma exteriorDerivativeWithin_normed (α : Form E V p) (s : Set E) (x : E) :
    exteriorDerivativeWithin α s x = extDerivWithin α s x := by
  rw [exteriorDerivativeWithin_eq, Form.toContinuousMap_normed, diffWithin_selfModel]; rfl

lemma exteriorDerivative_normed (α : Form E V p) (x : E) :
    exteriorDerivative α x = extDeriv α x := by rw [exteriorDerivative, exteriorDerivativeWithin_normed, extDerivWithin_univ]

end Normed

lemma exteriorDerivativeWithin_castDegree (h : p = q) (α : Form X V p) (s : Set X) (x : X) :
    exteriorDerivativeWithin (fun y => Alternating.castDegree h (α y)) s x =
      Alternating.castDegree (congrArg Nat.succ h) (exteriorDerivativeWithin α s x) := by cases h; rfl

lemma exteriorDerivativeWithin_of0 (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (f : X → V) :
    exteriorDerivativeWithin (fun y => Alternating.of0 (f y)) s x = Alternating.of1 (diffWithin f s x) := by
  exact extDerivWithin_constOfIsEmpty (f ∘ inverseCoord x) (hs x hx)

@[simp] lemma exteriorDerivativeWithin_zero (s : Set X) (x : X) :
    exteriorDerivativeWithin (0 : Form X V p) s x = 0 := by
  change extDerivWithin (fun _ => (0 : Alternating E V p)) _ _ = _
  simp [extDerivWithin]
  rw [ContinuousAlternatingMap.alternatizeUncurryFin, map_zero]

lemma exteriorDerivativeWithin_const_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (c : ℝ)
    (α : Form X V p) :
    exteriorDerivativeWithin (fun y => c • α y) s x = c • exteriorDerivativeWithin α s x := by
  rw [exteriorDerivativeWithin_leaf, exteriorDerivativeWithin_leaf]
  rw [← extDerivWithin_fun_smul c _ (hs x hx)]
  rfl

lemma exteriorDerivativeWithin_neg (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (α : Form X V p) :
    exteriorDerivativeWithin (fun y => - α y) s x = - exteriorDerivativeWithin α s x := by
  simpa using exteriorDerivativeWithin_const_smul hx hs (-1) α

section
variable [RegularModel X 0]

lemma exteriorDerivativeWithin_congr_insert (h : α =ᶠ[𝓝[insert x s] x] β) :
    exteriorDerivativeWithin α s x = exteriorDerivativeWithin β s x := by
  obtain ⟨hx, h⟩ : α x = β x ∧ α =ᶠ[𝓝[s] x] β := mem_nhdsWithin_insert.mp h
  rw [exteriorDerivativeWithin_def, exteriorDerivativeWithin_def]
  exact congrArg _ (diffWithin_congr' (h.mono fun _ => congrArg _) (congrArg _ hx))

lemma exteriorDerivativeWithin_congr (hx : x ∈ s) (h : α =ᶠ[𝓝[s] x] β) :
    exteriorDerivativeWithin α s x = exteriorDerivativeWithin β s x :=
  exteriorDerivativeWithin_congr_insert (by rwa [insert_eq_of_mem hx])

lemma exteriorDerivative_congr (h : α =ᶠ[𝓝 x] β) :
    exteriorDerivative α x = exteriorDerivative β x := by
  apply exteriorDerivativeWithin_congr (mem_univ x); rwa [nhdsWithin_univ]

lemma exteriorDerivativeWithin_congr_set (h : s =ᶠ[𝓝 x] t) (α : Form X V p) :
    exteriorDerivativeWithin α s x = exteriorDerivativeWithin α t x := by
  rw [exteriorDerivativeWithin_eq, exteriorDerivativeWithin_eq, diffWithin_congr_set _ h]

lemma exteriorDerivativeWithin_of_mem_nhds (hs : s ∈ 𝓝 x) (α : Form X V p) :
    exteriorDerivativeWithin α s x = exteriorDerivative α x :=
  exteriorDerivativeWithin_congr_set (eventuallyEqSet_univ.mpr hs) α

end

variable [RegularModel X 1]

lemma exteriorDerivativeWithin_mono_uniqueDiffWithinLeaf (hs : UniqueDiffWithinLeaf s x)
    (hst : t ∈ 𝓝[s] x)
    (hα : (forms 1 p).SmoothSectionWithin 1 α t x) :
    exteriorDerivativeWithin α s x = exteriorDerivativeWithin α t x :=
  congrArg _ (diffWithin_mono_uniqueDiffWithinLeaf hs (smoothSectionWithin_forms_one_iff.mp hα) hst)

lemma exteriorDerivativeWithin_subset (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hst : s ⊆ t)
    (hα : (forms 1 p).SmoothSectionWithin 1 α t x) :
    exteriorDerivativeWithin α s x = exteriorDerivativeWithin α t x :=
  exteriorDerivativeWithin_mono_uniqueDiffWithinLeaf (hs.uniqueDiffWithinLeaf hx) (mem_of_superset self_mem_nhdsWithin hst) hα

lemma exteriorDerivativeWithin_eq_exteriorDerivative (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionAt 1 α x) :
    exteriorDerivativeWithin α s x = exteriorDerivative α x :=
  exteriorDerivativeWithin_subset hx hs (subset_univ _) hα

private lemma leaf_diff (hα : (forms 1 p).SmoothSectionWithin 1 α s x) :
    DifferentiableWithinAt ℝ ((α.toContinuousMap x) ∘ inverseCoord x) (leafTargetOn x s) (coord x x) :=
  (smoothSectionWithin_forms_one_iff.mp hα).hasFDerivWithinAt_inChart.differentiableWithinAt

lemma exteriorDerivativeWithin_add (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (hβ : (forms 1 p).SmoothSectionWithin 1 β s x) :
    exteriorDerivativeWithin (fun y => α y + β y) s x = exteriorDerivativeWithin α s x + exteriorDerivativeWithin β s x :=
  extDerivWithin_fun_add (hs x hx) (leaf_diff hα) (leaf_diff hβ)

lemma exteriorDerivativeWithin_sub (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (hβ : (forms 1 p).SmoothSectionWithin 1 β s x) :
    exteriorDerivativeWithin (fun y => α y - β y) s x = exteriorDerivativeWithin α s x - exteriorDerivativeWithin β s x := by
  have h : (forms 1 p).SmoothSectionWithin 1 (fun y => -β y) s x := (smoothSectionWithin_forms_one_iff.mp hβ).neg
  simp only [sub_eq_add_neg]
  rw [exteriorDerivativeWithin_add hx hs hα h, exteriorDerivativeWithin_neg hx hs]

lemma exteriorDerivativeWithin_sum {ι : Type*} {r : Finset ι} {α : ι → Form X V p}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (h : ∀ i ∈ r, (forms 1 p).SmoothSectionWithin 1 (α i) s x) :
    exteriorDerivativeWithin (fun y => ∑ i ∈ r, α i y) s x = ∑ i ∈ r, exteriorDerivativeWithin (α i) s x := by
  simp only [exteriorDerivativeWithin_leaf, Alternating.pull_sum, extDerivWithin]
  have hd := fderivWithin_fun_sum (hs x hx) (fun i hi => leaf_diff (h i hi))
  erw [hd]
  exact map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E V) _ _

open ContinuousAlternatingMap in
lemma Form.au_map (L : V →L[ℝ] W) (a : E →L[ℝ] Alternating E V p) :
    alternatizeUncurryFin (Alternating.mapL L ∘L a) = Alternating.map L (alternatizeUncurryFin a) := by
  ext v
  simp [alternatizeUncurryFin_apply]

open ContinuousAlternatingMap in
lemma Form.au_pull (L : E →L[ℝ] F) (a : F →L[ℝ] Alternating F V p) :
    alternatizeUncurryFin (Alternating.pullL L ∘L a ∘L L) =
      Alternating.pull L (alternatizeUncurryFin a) := by
  ext v
  rw [alternatizeUncurryFin_apply, Alternating.pull_apply, alternatizeUncurryFin_apply]
  rfl

lemma exteriorDerivativeWithin_map_const (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (L : V →L[ℝ] W) :
    exteriorDerivativeWithin (fun y => Alternating.map L (α y)) s x = Alternating.map L (exteriorDerivativeWithin α s x) := by
  let M := Alternating.mapL (E := E) (n := p) L
  have hd : diffWithin (M ∘ α.toContinuousMap x) s x = M ∘L diffWithin (α.toContinuousMap x) s x :=
    diffWithin_eq (hs.uniqueDiffWithinLeaf hx)
      (M.hasFDerivAt.comp_hasFDerivWithinAt _
        (smoothSectionWithin_forms_one_iff.mp hα).hasFDerivWithinAt_inChart)
  rw [exteriorDerivativeWithin_eq, exteriorDerivativeWithin_eq, ← Form.au_map]
  exact congrArg _ hd

lemma exteriorDerivativeWithin_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (v : Fin (p+1) → E) :
    exteriorDerivativeWithin α s x v =
      ∑ i, (-1 : ℝ) ^ i.val •
        diffWithin (fun y => α y (fun j => (tangentBundle X).frame x y (i.removeNth v j))) s x (v i) := by
  refine (extDerivWithin_apply (leaf_diff hα) (hs x hx) v).trans ?_
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

-- ![v,w]
lemma exteriorDerivativeWithin_of1_apply {a : X → E →L[ℝ] V} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (ha : ((tangentBundle X).hom 1).SmoothSectionWithin 1 a s x) (v w : E) :
    exteriorDerivativeWithin (fun y => Alternating.of1 (a y)) s x ![v,w] =
      diffWithin (fun y => a y ((tangentBundle X).frame x y w)) s x v -
      diffWithin (fun y => a y ((tangentBundle X).frame x y v)) s x w := by
  rw [exteriorDerivativeWithin_apply hx hs ha.alternatingTensors_of1, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
             sub_eq_add_neg]
  rfl

lemma exteriorDerivativeWithin_add' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (hβ : (forms 1 p).SmoothSectionWithin 1 β s x) :
    exteriorDerivativeWithin (α + β) s x = exteriorDerivativeWithin α s x + exteriorDerivativeWithin β s x :=
  exteriorDerivativeWithin_add hx hs hα hβ

lemma exteriorDerivativeWithin_sub' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (hβ : (forms 1 p).SmoothSectionWithin 1 β s x) :
    exteriorDerivativeWithin (α - β) s x = exteriorDerivativeWithin α s x - exteriorDerivativeWithin β s x :=
  exteriorDerivativeWithin_sub hx hs hα hβ

omit [RegularModel X 1] in
lemma exteriorDerivativeWithin_neg' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (α : Form X V p) :
    exteriorDerivativeWithin (-α) s x = - exteriorDerivativeWithin α s x :=
  exteriorDerivativeWithin_neg hx hs α

omit [RegularModel X 1] in
lemma exteriorDerivativeWithin_const_smul' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (c : ℝ)
    (α : Form X V p) :
    exteriorDerivativeWithin (c • α) s x = c • exteriorDerivativeWithin α s x :=
  exteriorDerivativeWithin_const_smul hx hs c α

lemma exteriorDerivative_of0 (f : X → V) :
    exteriorDerivative (fun y => Alternating.of0 (f y)) x = Alternating.of1 (diff f x) :=
  exteriorDerivativeWithin_of0 (mem_univ x) uniqueDiffOnLeaves_univ f

lemma exteriorDerivative_add
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (hβ : (forms 1 p).SmoothSectionAt 1 β x) :
    exteriorDerivative (fun y => α y + β y) x = exteriorDerivative α x + exteriorDerivative β x :=
  exteriorDerivativeWithin_add (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma exteriorDerivative_sub
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (hβ : (forms 1 p).SmoothSectionAt 1 β x) :
    exteriorDerivative (fun y => α y - β y) x = exteriorDerivative α x - exteriorDerivative β x :=
  exteriorDerivativeWithin_sub (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma exteriorDerivative_add'
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (hβ : (forms 1 p).SmoothSectionAt 1 β x) :
    exteriorDerivative (α + β) x = exteriorDerivative α x + exteriorDerivative β x :=
  exteriorDerivativeWithin_add' (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma exteriorDerivative_sub'
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (hβ : (forms 1 p).SmoothSectionAt 1 β x) :
    exteriorDerivative (α - β) x = exteriorDerivative α x - exteriorDerivative β x :=
  exteriorDerivativeWithin_sub' (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma exteriorDerivative_neg (α : Form X V p) :
    exteriorDerivative (fun y => - α y) x = - exteriorDerivative α x :=
  exteriorDerivativeWithin_neg (mem_univ x) uniqueDiffOnLeaves_univ α

lemma exteriorDerivative_neg' (α : Form X V p) :
    exteriorDerivative (-α) x = - exteriorDerivative α x :=
  exteriorDerivativeWithin_neg' (mem_univ x) uniqueDiffOnLeaves_univ α

lemma exteriorDerivative_const_smul (c : ℝ) (α : Form X V p) :
    exteriorDerivative (fun y => c • α y) x = c • exteriorDerivative α x :=
  exteriorDerivativeWithin_const_smul (mem_univ x) uniqueDiffOnLeaves_univ c α

lemma exteriorDerivative_const_smul' (c : ℝ) (α : Form X V p) :
    exteriorDerivative (c • α) x = c • exteriorDerivative α x :=
  exteriorDerivativeWithin_const_smul' (mem_univ x) uniqueDiffOnLeaves_univ c α

lemma exteriorDerivative_map_const
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (L : V →L[ℝ] W) :
    exteriorDerivative (fun y => Alternating.map L (α y)) x = Alternating.map L (exteriorDerivative α x) :=
  exteriorDerivativeWithin_map_const (mem_univ x) uniqueDiffOnLeaves_univ hα L

end Yamabe.Manifolds

end

end

end OAI
