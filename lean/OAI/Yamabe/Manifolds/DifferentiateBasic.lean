module
public import OAI.Yamabe.Manifolds.ProductModel
public import OAI.Yamabe.Manifolds.Differentiate.Engine

namespace OAI

/-!
# Core `dy` rules
-/

public section
noncomputable section

open Set

namespace Yamabe.Manifolds

attribute [dy_op f] diffWithin
attribute [dy_abbrev] diff

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Z G : Type*} [TopologicalSpace Z] [Space Z] [Model Z G]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {s : Set X}

/-! ## Constants -/

@[dy]
lemma diffWithin_const_apply (y : Y) (v : E) :
    diffWithin (fun _ : X => y) s x v = 0 := by
  rw [diffWithin_const]
  rfl

/-! ## Parameters -/

variable {P : Type*} [TopologicalSpace P]

@[dy]
lemma diffWithin_paramMk_apply (f : X → Param P) (g : X → Y) (v : E) :
    diffWithin (fun x => (f x,g x)) s x v = diffWithin g s x v := rfl

@[dy]
lemma diffWithin_paramSnd_apply (f : X → Param P × Y) (v : E) :
    diffWithin (fun x => (f x).2) s x v = diffWithin f s x v := rfl

/-! ## Unfold products -/

section
variable {R S H : Type*}
  [TopologicalSpace (R × S)] [Space (R × S)] [Model (R × S) H]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

@[dy 100]
lemma diffWithin_unfold_prodMap {U V : Type*}
    (f : X → U → R) (g : X → V → S) (h : X → U × V) (v : E) :
    diffWithin (fun y => Prod.map (f y) (g y) (h y)) s x v =
      diffWithin (fun y => (f y (h y).1, g y (h y).2)) s x v := rfl

@[dy 100]
lemma diffWithin_unfold_swap (h : X → S × R) (v : E) :
    diffWithin (fun y => (h y).swap) s x v =
      diffWithin (fun y => ((h y).2, (h y).1)) s x v := rfl

end

variable [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1]

/-! ## Identity -/

@[dy]
lemma diffWithin_id_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (v : E) :
    diffWithin id s x v = v := by
  rw [diffWithin_id hx hs]
  rfl

@[dy]
lemma diffWithin_id'_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (v : E) :
    diffWithin (fun x => x) s x v = v :=
  diffWithin_id_apply hx hs v

/-! ## Products -/

@[dy]
lemma diffWithin_prodMk_apply {f : X → Y} {g : X → Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (hg : SmoothWithin 1 g s x)
    (v : E) :
    diffWithin (fun x => (f x,g x)) s x v =
      (diffWithin f s x v, diffWithin g s x v) := by
  rw [diffWithin_prodMk hx hs hf hg]
  rfl

@[dy]
lemma diffWithin_fst_apply {h : X → Y × Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hh : SmoothWithin 1 h s x) (v : E) :
    diffWithin (fun x => (h x).1) s x v = (diffWithin h s x v).1 := by
  rw [diffWithin_fst hx hs hh]
  rfl

@[dy]
lemma diffWithin_snd_apply {h : X → Y × Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hh : SmoothWithin 1 h s x) (v : E) :
    diffWithin (fun x => (h x).2) s x v = (diffWithin h s x v).2 := by
  rw [diffWithin_snd hx hs hh]
  rfl

/-! ## Composition -/

@[dy]
lemma diffWithin_comp_smoothAt_apply {f : X → Y} {g : Y → Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : SmoothAt 1 g (f x)) (hf : SmoothWithin 1 f s x)
    (v : E) :
    diffWithin (g ∘ f) s x v = diff g (f x) (diffWithin f s x v) := by
  rw [diffWithin_comp_smoothAt hx hs hg hf]
  rfl

@[dy_chain f g]
lemma diffWithin_comp'_smoothAt_apply {f : X → Y} {g : Y → Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hg : SmoothAt 1 g (f x)) (hf : SmoothWithin 1 f s x)
    (v : E) :
    diffWithin (fun x => g (f x)) s x v = diff g (f x) (diffWithin f s x v) :=
  diffWithin_comp_smoothAt_apply hx hs hg hf v

end Yamabe.Manifolds

end

end

end OAI
