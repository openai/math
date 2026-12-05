module

public import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-! Differentiating products and swap. -/

public section

open Set
namespace Yamabe.Manifolds

variable {X Y E F : Type*}
  [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [Space Y] [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [RegularModel X 1] [RegularModel Y 1] {z : X × Y}

lemma diffWithin_swap {s : Set (X × Y)} (hz : z ∈ s) (hs : UniqueDiffOnLeaves s) :
    diffWithin Prod.swap s z = (ContinuousLinearEquiv.prodComm ℝ E F).toContinuousLinearMap := by
  change diffWithin (fun p => (p.2, p.1)) s z = _
  rw [diffWithin_prodMk hz hs smoothWithin_snd smoothWithin_fst, diffWithin_prod2 hz hs, diffWithin_prod1 hz hs]
  rfl

lemma diff_swap (z : X × Y) :
    diff Prod.swap z = (ContinuousLinearEquiv.prodComm ℝ E F).toContinuousLinearMap :=
  diffWithin_swap (mem_univ _) uniqueDiffOnLeaves_univ

variable {X' Y' E' F' : Type*}
  [TopologicalSpace X'] [Space X'] [Model X' E'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace Y'] [Space Y'] [Model Y' F'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [RegularModel X' 1] [RegularModel Y' 1]
  {f : X → X'} {g : Y → Y'} {s : Set X} {t : Set Y}

lemma diffWithin_prodMap (hz : z ∈ s ×ˢ t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hf : SmoothWithin 1 f s z.1) (hg : SmoothWithin 1 g t z.2) :
    diffWithin (Prod.map f g) (s ×ˢ t) z =
      (diffWithin f s z.1).prodMap (diffWithin g t z.2) := by
  have h := hs.prod ht
  have h1 : MapsTo Prod.fst (s ×ˢ t) s := fun _ hx => hx.1
  have h2 : MapsTo Prod.snd (s ×ˢ t) t := fun _ hx => hx.2
  change diffWithin (fun p => ((f ∘ Prod.fst) p, (g ∘ Prod.snd) p)) _ _ = _
  rw [diffWithin_prodMk hz h (hf.comp smoothWithin_fst h1) (hg.comp smoothWithin_snd h2),
      diffWithin_comp hz h hf smoothWithin_fst h1, diffWithin_comp hz h hg smoothWithin_snd h2,
      diffWithin_prod1 hz h, diffWithin_prod2 hz h]
  rfl

lemma diff_prodMap (hf : SmoothAt 1 f z.1) (hg : SmoothAt 1 g z.2) :
    diff (Prod.map f g) z = (diff f z.1).prodMap (diff g z.2) := by
  simpa only [univ_prod_univ] using
    diffWithin_prodMap (z := z) ⟨mem_univ _, mem_univ _⟩ uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ hf hg

end Yamabe.Manifolds

end

end OAI
