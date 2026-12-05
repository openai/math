module

public import OAI.Yamabe.Manifolds.FormWedge
public import OAI.Yamabe.Manifolds.Bundle.FormCovariantDerivative
public import OAI.Yamabe.Manifolds.Bundle.Connection

namespace OAI

/-!
# Covariant exterior derivative: the pointwise algebra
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

local notation "ap" => ContinuousLinearMap.id ℝ _

namespace Bundle

lemma covariantExteriorWithin_def (P : VectorBundle X U) (A : VectorConnection X U)
    (α : Form X U p) (s : Set X) (x : X) :
    P.covariantExteriorWithin A α s x =
      exteriorDerivativeWithin (fun y => Alternating.map (P.frame x y).symm.toContinuousLinearMap (α y)) s x +
      Alternating.castDegree (Nat.add_comm 1 p) (Alternating.wedge ap (Alternating.of1 (A x)) (α x)) := rfl

lemma covariantExteriorWithin_trivial (A : VectorConnection X U) (α : Form X U p) (s : Set X)
    (x : X) :
    covariantExteriorWithin 1 A α s x =
      exteriorDerivativeWithin α s x + Alternating.castDegree (Nat.add_comm 1 p) (Alternating.wedge ap (Alternating.of1 (A x)) (α x)) := rfl

lemma covariantExteriorWithin_trivial_zero (α : Form X U p) (s : Set X) :
    covariantExteriorWithin 1 0 α s = exteriorDerivativeWithin α s := by
  funext x
  rw [covariantExteriorWithin_trivial, Pi.zero_apply, Alternating.of1_zero, Alternating.wedge_zero_left,
      Alternating.castDegree_zero, add_zero]

lemma covariantExterior_trivial_zero (α : Form X U p) :
    covariantExterior 1 0 α = exteriorDerivative α :=
  covariantExteriorWithin_trivial_zero _ _

lemma SmoothSectionWithin.form_frame {P : VectorBundle X U} {α : Form X U p}
    (hα : (P.forms p).SmoothSectionWithin n α s x) :
    (forms 1 p).SmoothSectionWithin n (fun y => Alternating.map (P.frame x y).symm.toContinuousLinearMap (α y)) s x :=
  hα

lemma smoothSectionWithin_form_frame_iff {P : VectorBundle X U} {α : Form X U p} :
    (P.forms p).SmoothSectionWithin n α s x ↔
     (forms 1 p).SmoothSectionWithin n (fun y => Alternating.map (P.frame x y).symm.toContinuousLinearMap (α y)) s x := .rfl

variable (P : VectorBundle X U)

lemma covariantExteriorWithin_conn_congr {A A' : VectorConnection X U} (h : A x = A' x)
    (α : Form X U p) (s : Set X) :
    P.covariantExteriorWithin A α s x = P.covariantExteriorWithin A' α s x := by rw [covariantExteriorWithin_def, covariantExteriorWithin_def, h]

variable (A : VectorConnection X U)

lemma covariantExteriorWithin_conn_add (a : VectorConnection X U) (α : Form X U p) (s : Set X)
    (x : X) :
    P.covariantExteriorWithin (A+a) α s x =
      P.covariantExteriorWithin A α s x +
        Alternating.castDegree (Nat.add_comm 1 p) (Alternating.wedge ap (Alternating.of1 (a x)) (α x)) := by
  rw [covariantExteriorWithin_def, covariantExteriorWithin_def, Pi.add_apply, Alternating.of1_add, Alternating.wedge_add_left, Alternating.castDegree_add,
      add_assoc]

lemma covariantExteriorWithin_castDegree (h : p = q) (α : Form X U p) (s : Set X) (x : X) :
    P.covariantExteriorWithin A (fun y => Alternating.castDegree h (α y)) s x =
      Alternating.castDegree (congrArg Nat.succ h) (P.covariantExteriorWithin A α s x) := by cases h; rfl

lemma covariantExteriorWithin_of0 (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (f : X → U) :
    P.covariantExteriorWithin A (fun y => Alternating.of0 (f y)) s x = Alternating.of1 (P.covariantDerivativeWithin A f s x) := by
  rw [covariantExteriorWithin_def]
  simp only [Alternating.map_of0]
  rw [exteriorDerivativeWithin_of0 hx hs, Alternating.wedge_deg0_right]
  rfl

@[simp] lemma covariantExteriorWithin_zero (s : Set X) (x : X) :
    P.covariantExteriorWithin A (0 : Form X U p) s x = 0 := by
  rw [covariantExteriorWithin_def]
  simp only [Pi.zero_apply, Alternating.map_zero_right, Alternating.wedge_zero_right, Alternating.castDegree_zero, add_zero]
  exact exteriorDerivativeWithin_zero s x

lemma covariantExteriorWithin_const_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (c : ℝ)
    (α : Form X U p) :
    P.covariantExteriorWithin A (fun y => c • α y) s x = c • P.covariantExteriorWithin A α s x := by
  rw [covariantExteriorWithin_def, covariantExteriorWithin_def, Alternating.wedge_smul_right, Alternating.castDegree_smul]
  simp only [Alternating.map_smul_right]
  rw [exteriorDerivativeWithin_const_smul hx hs, smul_add]

lemma covariantExterior_const_smul [RegularModel X 1] (c : ℝ) (α : Form X U p) :
    P.covariantExterior A (fun y => c • α y) x = c • P.covariantExterior A α x :=
  covariantExteriorWithin_const_smul P A (mem_univ x) uniqueDiffOnLeaves_univ c α

lemma covariantExteriorWithin_const_smul' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (c : ℝ)
    (α : Form X U p) :
    P.covariantExteriorWithin A (c • α) s x = c • P.covariantExteriorWithin A α s x :=
  P.covariantExteriorWithin_const_smul A hx hs c α

lemma covariantExterior_const_smul' [RegularModel X 1] (c : ℝ) (α : Form X U p) :
    P.covariantExterior A (c • α) x = c • P.covariantExterior A α x :=
  covariantExteriorWithin_const_smul' P A (mem_univ x) uniqueDiffOnLeaves_univ c α

lemma covariantExteriorWithin_neg (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (α : Form X U p) :
    P.covariantExteriorWithin A (fun y => -α y) s x = - P.covariantExteriorWithin A α s x := by
  simpa using P.covariantExteriorWithin_const_smul A hx hs (-1) α

lemma covariantExterior_neg [RegularModel X 1] (α : Form X U p) :
    P.covariantExterior A (fun y => -α y) x = - P.covariantExterior A α x :=
  covariantExteriorWithin_neg P A (mem_univ x) uniqueDiffOnLeaves_univ α

lemma covariantExteriorWithin_neg' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (α : Form X U p) :
    P.covariantExteriorWithin A (-α) s x = - P.covariantExteriorWithin A α s x :=
  P.covariantExteriorWithin_neg A hx hs α

lemma covariantExterior_neg' [RegularModel X 1] (α : Form X U p) :
    P.covariantExterior A (-α) x = - P.covariantExterior A α x :=
  covariantExteriorWithin_neg' P A (mem_univ x) uniqueDiffOnLeaves_univ α

section First
variable [RegularModel X 1] {α β : Form X U p} {t : Set X}

lemma covariantExterior_of0 (f : X → U) (x : X) :
    P.covariantExterior A (fun y => Alternating.of0 (f y)) x = Alternating.of1 (P.covariantDerivative A f x) :=
  P.covariantExteriorWithin_of0 A (mem_univ x) uniqueDiffOnLeaves_univ _

lemma covariantExteriorWithin_congr (hx : x ∈ s) (h : α =ᶠ[𝓝[s] x] β) :
    P.covariantExteriorWithin A α s x = P.covariantExteriorWithin A β s x := by
  rw [covariantExteriorWithin_def, covariantExteriorWithin_def, h.self_of_nhdsWithin hx]
  exact congrArg (· + _) (exteriorDerivativeWithin_congr hx (h.mono fun _ => congrArg _))

lemma covariantExterior_congr (h : α =ᶠ[𝓝 x] β) :
    P.covariantExterior A α x = P.covariantExterior A β x :=
  P.covariantExteriorWithin_congr A (mem_univ x) (by rwa [nhdsWithin_univ])

lemma covariantExteriorWithin_congr_set (h : s =ᶠ[𝓝 x] t) (α : Form X U p) :
    P.covariantExteriorWithin A α s x = P.covariantExteriorWithin A α t x := by
  rw [covariantExteriorWithin_def, covariantExteriorWithin_def, exteriorDerivativeWithin_congr_set h]

lemma covariantExteriorWithin_of_mem_nhds (hs : s ∈ 𝓝 x) (α : Form X U p) :
    P.covariantExteriorWithin A α s x = P.covariantExterior A α x :=
  P.covariantExteriorWithin_congr_set A (eventuallyEqSet_univ.mpr hs) α

lemma covariantExteriorWithin_mono_uniqueDiffWithinLeaf (hs : UniqueDiffWithinLeaf s x)
    (hst : t ∈ 𝓝[s] x)
    (hα : (P.forms p).SmoothSectionWithin 1 α t x) :
    P.covariantExteriorWithin A α s x = P.covariantExteriorWithin A α t x := by
  rw [covariantExteriorWithin_def, covariantExteriorWithin_def, exteriorDerivativeWithin_mono_uniqueDiffWithinLeaf hs hst hα.form_frame]

lemma covariantExteriorWithin_subset (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hst : s ⊆ t)
    (hα : (P.forms p).SmoothSectionWithin 1 α t x) :
    P.covariantExteriorWithin A α s x = P.covariantExteriorWithin A α t x := by
  rw [covariantExteriorWithin_def, covariantExteriorWithin_def, exteriorDerivativeWithin_subset hx hs hst hα.form_frame]

lemma covariantExteriorWithin_eq_covariantExterior (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (P.forms p).SmoothSectionAt 1 α x) :
    P.covariantExteriorWithin A α s x = P.covariantExterior A α x :=
  P.covariantExteriorWithin_subset A hx hs (subset_univ _) hα

lemma covariantExteriorWithin_add (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) (hβ : (P.forms p).SmoothSectionWithin 1 β s x) :
    P.covariantExteriorWithin A (fun y => α y + β y) s x = P.covariantExteriorWithin A α s x + P.covariantExteriorWithin A β s x := by
  simp only [covariantExteriorWithin_def, Alternating.map_add_right, Alternating.wedge_add_right, Alternating.castDegree_add]
  rw [exteriorDerivativeWithin_add hx hs hα.form_frame hβ.form_frame, add_add_add_comm]

lemma covariantExterior_add
    (hα : (P.forms p).SmoothSectionAt 1 α x) (hβ : (P.forms p).SmoothSectionAt 1 β x) :
    P.covariantExterior A (fun y => α y + β y) x = P.covariantExterior A α x + P.covariantExterior A β x :=
  covariantExteriorWithin_add P A (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma covariantExteriorWithin_add' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) (hβ : (P.forms p).SmoothSectionWithin 1 β s x) :
    P.covariantExteriorWithin A (α + β) s x = P.covariantExteriorWithin A α s x + P.covariantExteriorWithin A β s x :=
  P.covariantExteriorWithin_add A hx hs hα hβ

lemma covariantExterior_add'
    (hα : (P.forms p).SmoothSectionAt 1 α x) (hβ : (P.forms p).SmoothSectionAt 1 β x) :
    P.covariantExterior A (α + β) x = P.covariantExterior A α x + P.covariantExterior A β x :=
  covariantExteriorWithin_add' P A (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma covariantExteriorWithin_sub (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) (hβ : (P.forms p).SmoothSectionWithin 1 β s x) :
    P.covariantExteriorWithin A (fun y => α y - β y) s x = P.covariantExteriorWithin A α s x - P.covariantExteriorWithin A β s x := by
  simp only [sub_eq_add_neg]
  rw [covariantExteriorWithin_add P A hx hs hα hβ.neg, covariantExteriorWithin_neg P A hx hs]

lemma covariantExterior_sub
    (hα : (P.forms p).SmoothSectionAt 1 α x) (hβ : (P.forms p).SmoothSectionAt 1 β x) :
    P.covariantExterior A (fun y => α y - β y) x = P.covariantExterior A α x - P.covariantExterior A β x :=
  covariantExteriorWithin_sub P A (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma covariantExteriorWithin_sub' (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) (hβ : (P.forms p).SmoothSectionWithin 1 β s x) :
    P.covariantExteriorWithin A (α - β) s x = P.covariantExteriorWithin A α s x - P.covariantExteriorWithin A β s x :=
  P.covariantExteriorWithin_sub A hx hs hα hβ

lemma covariantExterior_sub'
    (hα : (P.forms p).SmoothSectionAt 1 α x) (hβ : (P.forms p).SmoothSectionAt 1 β x) :
    P.covariantExterior A (α - β) x = P.covariantExterior A α x - P.covariantExterior A β x :=
  covariantExteriorWithin_sub' P A (mem_univ x) uniqueDiffOnLeaves_univ hα hβ

lemma covariantExteriorWithin_sum {ι : Type*} {r : Finset ι} {α : ι → Form X U p}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (h : ∀ i ∈ r, (P.forms p).SmoothSectionWithin 1 (α i) s x) :
    P.covariantExteriorWithin A (fun y => ∑ i ∈ r, α i y) s x = ∑ i ∈ r, P.covariantExteriorWithin A (α i) s x := by
  simp only [covariantExteriorWithin_def, Alternating.map_sum_right, Alternating.wedge_sum_right, Alternating.castDegree_sum]
  rw [exteriorDerivativeWithin_sum hx hs (fun i hi => (h i hi).form_frame), Finset.sum_add_distrib]

end First

/-- In particular, if K x is symmetric (torsion-free), exterior covariant
derivative equals alternation of covariant derivative. -/
lemma covariantExteriorWithin_of1_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (a : X → E →L[ℝ] U) (K : VectorConnection X E) (v w : E) :
    P.covariantExteriorWithin A (fun y => Alternating.of1 (a y)) s x ![v,w] =
      ((tangentBundle X).hom P).covariantDerivativeWithin (K.hom A) a s x v w -
      ((tangentBundle X).hom P).covariantDerivativeWithin (K.hom A) a s x w v +
      a x (K x v w - K x w v) := by
  let a' := fun y => (((tangentBundle X).hom P).frame x y).symm (a y)
  have hd : diffWithin
      (fun y => Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap
        (Alternating.map (P.frame x y).symm.toContinuousLinearMap (Alternating.of1 (a y)))) s x =
      Alternating.equiv1.toContinuousLinearEquiv.toContinuousLinearMap ∘L diffWithin a' s x :=
    Alternating.equiv1.comp_fderivWithin (f := a' ∘ inverseCoord x) (hs x hx)
  rw [covariantExteriorWithin_def, exteriorDerivativeWithin_def, hd, ContinuousAlternatingMap.add_apply, Alternating.castDegree_rfl,
      Alternating.wedge_one_one, Alternating.alternatingUncurry_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  let d := diffWithin a' s x
  change d v w + -d w v + (A x v (a x w) - A x w (a x v)) =
    d v w + (A x v (a x w) - a x (K x v w)) -
    (d w v + (A x w (a x v) - a x (K x w v))) + a x _
  rw [map_sub]
  abel

lemma covariantExterior_of1_apply [RegularModel X 1]
    (a : X → E →L[ℝ] U) (K : VectorConnection X E) (v w : E) :
    P.covariantExterior A (fun y => Alternating.of1 (a y)) x ![v,w] =
      ((tangentBundle X).hom P).covariantDerivative (K.hom A) a x v w -
      ((tangentBundle X).hom P).covariantDerivative (K.hom A) a x w v +
      a x (K x v w - K x w v) :=
  covariantExteriorWithin_of1_apply P A (mem_univ x) uniqueDiffOnLeaves_univ a K v w

lemma covariantExteriorWithin_of1_id (K : VectorConnection X E) (s : Set X) (x : X) (v w : E) :
    (tangentBundle X).covariantExteriorWithin K (fun _ => Alternating.of1 (ContinuousLinearMap.id ℝ E)) s x ![v,w] =
      K x v w - K x w v := by
  rw [covariantExteriorWithin_def, exteriorDerivativeWithin_def]
  have h : ∀ y : X, Alternating.pull ((tangentBundle X).frame x y).toContinuousLinearMap
      (Alternating.map ((tangentBundle X).frame x y).symm (Alternating.of1 ap)) = Alternating.of1 ap := by
    intro y
    ext z
    exact (((tangentBundle X).frame x y).symm_apply_apply (z 0))
  simp only [h, diffWithin, Function.comp_def]
  rw [fderivWithin_fun_const, ContinuousAlternatingMap.alternatizeUncurryFin,
      Pi.zero_apply, map_zero, zero_add, Alternating.castDegree_rfl, Alternating.wedge_one_one]
  rfl

-- pullback strict using pulled frame no Good!
lemma covariantExteriorWithin_pullFormWithin' [RegularModel X 2] [RegularModel Y 2]
    (Q : VectorBundle Y U) (B : VectorConnection Y U) {α : Form Y U p} {f : X → Y} {t : Set Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (Q.forms p).SmoothSectionWithin 1 α t (f x)) (hf : SmoothWithin 2 f s x) (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t) :
    (Q.pull f).covariantExteriorWithin (Connection.pullWithin f s B) (pullFormWithin f s α) s x =
      pullFormWithin f s (Q.covariantExteriorWithin B α t) x := by
  rw [covariantExteriorWithin_def]
  change _ = Alternating.pull _ _
  rw [covariantExteriorWithin_def, Alternating.pull_add, Alternating.pull_castDegree, Alternating.pull_wedge]
  exact congrArg (· + _) (exteriorDerivativeWithin_pullFormWithin' hx hs hα.form_frame hf hm)

lemma covariantExteriorWithin_pullFormWithin [RegularModel X 2] [RegularModel Y 2]
    (Q : VectorBundle Y U) (B : VectorConnection Y U) {α : Form Y U p} {f : X → Y} {t : Set Y}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hα : (Q.forms p).SmoothSectionWithin 1 α t (f x)) (hf : SmoothWithin 2 f s x) (hm : MapsTo f s t) :
    (Q.pull f).covariantExteriorWithin (Connection.pullWithin f s B) (pullFormWithin f s α) s x =
      pullFormWithin f s (Q.covariantExteriorWithin B α t) x :=
  Q.covariantExteriorWithin_pullFormWithin' B hx hs hα hf (eventually_mem_nhdsWithin.mono hm)

lemma covariantExterior_pullForm [RegularModel X 2] [RegularModel Y 2]
    (Q : VectorBundle Y U) (B : VectorConnection Y U) {α : Form Y U p} {f : X → Y}
    (hα : (Q.forms p).SmoothSectionAt 1 α (f x)) (hf : SmoothAt 2 f x) :
    (Q.pull f).covariantExterior (Connection.pull f B) (pullForm f α) x = pullForm f (Q.covariantExterior B α) x :=
  Q.covariantExteriorWithin_pullFormWithin B (mem_univ x) uniqueDiffOnLeaves_univ hα hf (mapsTo_univ _ _)

end Bundle

lemma Alternating.wedge_action (A : E →L[ℝ] U →L[ℝ] U)
    (B : E →L[ℝ] V →L[ℝ] V) (C : E →L[ℝ] W →L[ℝ] W)
    (L : U →L[ℝ] V →L[ℝ] W)
    (h : ∀ z u v, C z (L u v) = L (A z u) v + L u (B z v))
    (a : Alternating E U p) (b : Alternating E V q) :
    Alternating.castDegree (Nat.add_comm 1 (p+q)) (Alternating.wedge ap (Alternating.of1 C) (Alternating.wedge L a b)) =
      Alternating.castDegree (add_right_comm p 1 q)
        (Alternating.wedge L (Alternating.castDegree (Nat.add_comm 1 p) (Alternating.wedge ap (Alternating.of1 A) a)) b) +
      (-1 : ℝ)^p • Alternating.wedge L a
        (Alternating.castDegree (Nat.add_comm 1 q) (Alternating.wedge ap (Alternating.of1 B) b)) := by
  have e : (Alternating.mapL (V := W)).flip (Alternating.wedge L a b) ∘L C =
      (Alternating.wedgeL (m := p) L).flip b ∘L Alternating.mapL.flip a ∘L A +
      Alternating.wedgeL (n := q) L a ∘L Alternating.mapL.flip b ∘L B := by
    refine ContinuousLinearMap.ext fun z => ?_
    change Alternating.map (C z) _ =
      Alternating.wedge L (Alternating.map (A z) a) b + Alternating.wedge L a (Alternating.map (B z) b)
    rw [Alternating.wedge_map_left L (A z) (L ∘L A z) (fun _ _ => rfl),
        Alternating.wedge_map_right L (B z) (L.flip.comp (B z)).flip (fun _ _ => rfl),
        ← Alternating.wedge_add_coeff]
    exact Alternating.map_wedge _ _ _ (h z) a b
  rw [← Alternating.alternatingUncurry_map, e, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      Alternating.alternatingUncurry_wedge_left, Alternating.alternatingUncurry_wedge_right, Alternating.alternatingUncurry_map, Alternating.alternatingUncurry_map]

namespace Bundle

variable [RegularModel X 1] {P : VectorBundle X U} {Q : VectorBundle X V}

lemma covariantExteriorWithin_wedge_const {R : VectorBundle X W} (A : VectorConnection X U)
    (B : VectorConnection X V) (C : VectorConnection X W)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (L : U →L[ℝ] V →L[ℝ] W)
    (hfr : ∀ y u v, L (P.frame x y u) (Q.frame x y v) = R.frame x y (L u v))
    (hinf : ∀ z u v, C x z (L u v) = L (A x z u) v + L u (B x z v))
    {α : Form X U p} {β : Form X V q}
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) (hβ : (Q.forms q).SmoothSectionWithin 1 β s x) :
    R.covariantExteriorWithin C (fun y => Alternating.wedge L (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.wedge L (P.covariantExteriorWithin A α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge L (α x) (Q.covariantExteriorWithin B β s x) := by
  have he : ∀ y, Alternating.map (R.frame x y).symm.toContinuousLinearMap
      (Alternating.wedge L (α y) (β y)) =
      Alternating.wedge L (Alternating.map (P.frame x y).symm (α y)) (Alternating.map (Q.frame x y).symm (β y)) := by
    intro y
    apply Alternating.map_wedge_map
    intro u v
    apply (R.frame x y).injective
    rw [← hfr]
    simp
  simp only [covariantExteriorWithin_def, he]
  rw [exteriorDerivativeWithin_wedge hx hs hα.form_frame hβ.form_frame L, hP, hQ,
      Alternating.wedge_action _ _ _ L hinf, Alternating.wedge_add_left,
      Alternating.wedge_add_right, Alternating.castDegree_add, smul_add]
  exact add_add_add_comm _ _ _ _

lemma covariantExteriorWithin_wedge_apply (A : VectorConnection X U) (B : VectorConnection X V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {α : Form X (U →L[ℝ] V) p} {β : Form X U q}
    (hα : ((P.hom Q).forms p).SmoothSectionWithin 1 α s x) (hβ : (P.forms q).SmoothSectionWithin 1 β s x) :
    Q.covariantExteriorWithin B (fun y => Alternating.wedge ap (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q)
        (Alternating.wedge ap ((P.hom Q).covariantExteriorWithin (A.hom B) α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge ap (α x) (P.covariantExteriorWithin A β s x) := by
  apply covariantExteriorWithin_wedge_const (A.hom B) A B hx hs (by rw [frame_hom, hP, hQ]; rfl) hP ap _ _ hα hβ
  · intro y f v
    change Q.frame x y (f ((P.frame x y).symm (P.frame x y v))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]; rfl
  · intro z f v
    exact (sub_add_cancel _ _).symm

variable {α : Form X U p} {β : Form X V q}

lemma covariantExteriorWithin_map (A : VectorConnection X U) (B : VectorConnection X V)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {f : X → U →L[ℝ] V}
    (hf : (P.hom Q).SmoothSectionWithin 1 f s x) (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    Q.covariantExteriorWithin B (fun y => Alternating.map (f y) (α y)) s x =
      Alternating.map (f x) (P.covariantExteriorWithin A α s x) +
      Alternating.castDegree (Nat.add_comm 1 p)
        (Alternating.wedge ap (Alternating.of1 ((P.hom Q).covariantDerivativeWithin (A.hom B) f s x)) (α x)) := by
  have h := covariantExteriorWithin_wedge_apply A B hx hs hP hQ (hf.alternatingTensors_of0 (tangentBundle X)) hα
  rw [covariantExteriorWithin_of0 _ _ hx hs] at h
  simp only [Alternating.wedge_deg0_left, Alternating.to0_of0, pow_zero, one_smul, covariantExteriorWithin_castDegree] at h
  have h' := congrArg (Alternating.castDegree (congrArg Nat.succ (Nat.zero_add p))) h
  rw [add_comm (Alternating.map _ _)]
  simpa only [Alternating.castDegree_add, Alternating.castDegree_castDegree, Alternating.castDegree_rfl] using! h'

lemma covariantExterior_map (A : VectorConnection X U) (B : VectorConnection X V)
     (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {f : X → U →L[ℝ] V}
    (hf : (P.hom Q).SmoothSectionAt 1 f x) (hα : (P.forms p).SmoothSectionAt 1 α x) :
    Q.covariantExterior B (fun y => Alternating.map (f y) (α y)) x =
      Alternating.map (f x) (P.covariantExterior A α x) +
      Alternating.castDegree (Nat.add_comm 1 p)
        (Alternating.wedge ap (Alternating.of1 ((P.hom Q).covariantDerivative (A.hom B) f x)) (α x)) :=
  covariantExteriorWithin_map A B (mem_univ x) uniqueDiffOnLeaves_univ hP hQ hf hα

lemma covariantExteriorWithin_map_of_parallel {A : VectorConnection X U} {B : VectorConnection X V}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {f : X → U →L[ℝ] V} (hf : (P.hom Q).SmoothSectionWithin 1 f s x)
    (hpar : (P.hom Q).covariantDerivativeWithin (A.hom B) f s x = 0)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    Q.covariantExteriorWithin B (fun y => Alternating.map (f y) (α y)) s x =
      Alternating.map (f x) (P.covariantExteriorWithin A α s x) := by
  rw [covariantExteriorWithin_map A B hx hs hP hQ hf hα, hpar, Alternating.of1_zero, Alternating.wedge_zero_left,
      Alternating.castDegree_zero, add_zero]

lemma covariantExterior_map_of_parallel {A : VectorConnection X U} {B : VectorConnection X V}
     (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    {f : X → U →L[ℝ] V} (hf : (P.hom Q).SmoothSectionAt 1 f x)
    (hpar : (P.hom Q).covariantDerivative (A.hom B) f x = 0)
    (hα : (P.forms p).SmoothSectionAt 1 α x) :
    Q.covariantExterior B (fun y => Alternating.map (f y) (α y)) x =
      Alternating.map (f x) (P.covariantExterior A α x) :=
  covariantExteriorWithin_map_of_parallel (mem_univ x) uniqueDiffOnLeaves_univ hP hQ hf hpar hα

lemma covariantExteriorWithin_wedge {R : VectorBundle X W} {A : VectorConnection X U}
    {B : VectorConnection X V} {C : VectorConnection X W}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1) (hR : R.frame x x = 1)
    {L : X → U →L[ℝ] V →L[ℝ] W}
    (hL : (P.hom (Q.hom R)).SmoothSectionWithin 1 L s x)
    (hpar : (P.hom (Q.hom R)).covariantDerivativeWithin (A.hom (B.hom C)) L s x = 0)
    (hα : (P.forms p).SmoothSectionWithin 1 α s x) (hβ : (Q.forms q).SmoothSectionWithin 1 β s x) :
    R.covariantExteriorWithin C (fun y => Alternating.wedge (L y) (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.wedge (L x) (P.covariantExteriorWithin A α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge (L x) (α x) (Q.covariantExteriorWithin B β s x) := by
  have h := covariantExteriorWithin_wedge_apply B C hx hs hQ hR (hL.alternatingTensors_map hα) hβ
  rw [covariantExteriorWithin_map_of_parallel hx hs hP (by rw [frame_hom, hQ, hR]; rfl) hL hpar hα] at h
  simpa only [Alternating.wedge_map_left ap (L _) _ (fun _ _ => rfl)] using h

lemma covariantExterior_wedge {R : VectorBundle X W} {A : VectorConnection X U}
    {B : VectorConnection X V} {C : VectorConnection X W}
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1) (hR : R.frame x x = 1)
    {L : X → U →L[ℝ] V →L[ℝ] W}
    (hL : (P.hom (Q.hom R)).SmoothSectionAt 1 L x)
    (hpar : (P.hom (Q.hom R)).covariantDerivative (A.hom (B.hom C)) L x = 0)
    (hα : (P.forms p).SmoothSectionAt 1 α x) (hβ : (Q.forms q).SmoothSectionAt 1 β x) :
    R.covariantExterior C (fun y => Alternating.wedge (L y) (α y) (β y)) x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.wedge (L x) (P.covariantExterior A α x) (β x)) +
      (-1 : ℝ)^p • Alternating.wedge (L x) (α x) (Q.covariantExterior B β x) :=
  covariantExteriorWithin_wedge (mem_univ x) uniqueDiffOnLeaves_univ hP hQ hR hL hpar hα hβ

lemma covariantExteriorWithin_scalarWedge (B : VectorConnection X V) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hQ : Q.frame x x = 1)
    {α : Form X ℝ p}
    (hα : (forms 1 p).SmoothSectionWithin 1 α s x) (hβ : (Q.forms q).SmoothSectionWithin 1 β s x) :
    Q.covariantExteriorWithin B (fun y => Alternating.scalarWedge (α y) (β y)) s x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.scalarWedge (exteriorDerivativeWithin α s x) (β x)) +
      (-1 : ℝ)^p • Alternating.scalarWedge (α x) (Q.covariantExteriorWithin B β s x) := by
  rw [← covariantExteriorWithin_trivial_zero]
  apply covariantExteriorWithin_wedge_const 0 B B hx hs (show (1 : VectorBundle X ℝ).frame x x = _ from rfl)
    hQ (ContinuousLinearMap.lsmul ℝ ℝ) _ _ hα hβ
  · intro y r u
    exact (map_smul (Q.frame x y) r u).symm
  · intro z r u
    change B x z (r • u) = (0 : ℝ) • u + r • B x z u
    rw [map_smul, zero_smul, zero_add]

lemma covariantExterior_scalarWedge (B : VectorConnection X V) (hQ : Q.frame x x = 1)
    {α : Form X ℝ p}
    (hα : (forms 1 p).SmoothSectionAt 1 α x) (hβ : (Q.forms q).SmoothSectionAt 1 β x) :
    Q.covariantExterior B (fun y => Alternating.scalarWedge (α y) (β y)) x =
      Alternating.castDegree (add_right_comm p 1 q) (Alternating.scalarWedge (exteriorDerivative α x) (β x)) +
      (-1 : ℝ)^p • Alternating.scalarWedge (α x) (Q.covariantExterior B β x) :=
  covariantExteriorWithin_scalarWedge B (mem_univ x) uniqueDiffOnLeaves_univ hQ hα hβ

lemma covariantExteriorWithin_smul (A : VectorConnection X U) (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1)
    {c : X → ℝ} (hc : SmoothWithin 1 c s x) (hα : (P.forms p).SmoothSectionWithin 1 α s x) :
    P.covariantExteriorWithin A (fun y => c y • α y) s x =
      Alternating.castDegree (Nat.add_comm 1 p) (Alternating.scalarWedge (Alternating.of1 (diffWithin c s x)) (α x)) +
      c x • P.covariantExteriorWithin A α s x := by
  simp only [covariantExteriorWithin_def, Alternating.map_smul_right]
  rw [exteriorDerivativeWithin_smul hx hs hc hα.form_frame, hP,
      Alternating.wedge_smul_right, Alternating.castDegree_smul, add_assoc, smul_add]
  rfl

lemma covariantExterior_smul (A : VectorConnection X U) (hP : P.frame x x = 1)
    {c : X → ℝ} (hc : SmoothAt 1 c x) (hα : (P.forms p).SmoothSectionAt 1 α x) :
    P.covariantExterior A (fun y => c y • α y) x =
      Alternating.castDegree (Nat.add_comm 1 p) (Alternating.scalarWedge (Alternating.of1 (diff c x)) (α x)) +
      c x • P.covariantExterior A α x :=
  covariantExteriorWithin_smul A (mem_univ x) uniqueDiffOnLeaves_univ hP hc hα

end Bundle

end Yamabe.Manifolds

end

end

end OAI
