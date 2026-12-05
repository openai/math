module

public import OAI.Yamabe.Gauge.ContinuousGaugeFixing
public import OAI.Analysis.Fredholm.QuasiIsomorphism
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

namespace OAI

/-!
# Embeddings of Fredholm pairs

We show the following properties.

* A pair of compatible augmentations gives quasi-isomorphic operators
  (`CompatibleRows.inj`, `CompatibleRows.surj`).
* Such augmentations form an affine space.
* They exist, geometrically and continuously, given just a splitting of the
  gauge inclusion.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Function Filter Topology

namespace Yamabe.Gauge.OperatorPair

variable {G X Y G' X' Y' W : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (P : OperatorPair G X Y) (Q : OperatorPair G' X' Y')
    (h : G →L[ℝ] G') (i : X →L[ℝ] X') (j : Y →L[ℝ] Y') (r : X' →L[ℝ] W)

variable (p : G' →L[ℝ] G)

/-- Acyclic extension, with a choice of splitting in gauge. -/
structure Embedding : Prop where
  source : P.IsFredholm
  target : Q.IsFredholm
  gauge : ∀ g, Q.L (h g) = i (P.L g)
  eqn : ∀ x, Q.D (i x) = j (P.D x)
  left : ∀ g, p (h g) = g
  injective_i : Injective i
  injective_j : Injective j
  annihilates_image : ∀ x, r (i x) = 0
  gauge_injective : ∀ g', r (Q.L g') = 0 → g' ∈ h.range
  gauge_surjective : ∀ w, ∃ g', r (Q.L g') = w
  augmented_injective : ∀ x', Q.D x' ∈ j.range → r x' = 0 → x' ∈ i.range
  augmented_surjective : ∀ y' w, ∃ x', Q.D x' - y' ∈ j.range ∧ r x' = w

namespace Embedding

variable {P Q h i j r p}

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma injective_h (e : P.Embedding Q h i j r p) : Injective h :=
  LeftInverse.injective (g := p) e.left

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma injective_total (e : P.Embedding Q h i j r p) : Injective (j.prodMap h) :=
  fun _ _ he => Prod.ext (e.injective_j (congrArg Prod.fst he)) (e.injective_h (congrArg Prod.snd he))

/-! ## Compatible augmentation -/

/-- Compatible rows on both sides. -/
structure CompatibleRows (_e : P.Embedding Q h i j r p) (B : X →L[ℝ] G) (C : X' →L[ℝ] G') : Prop where
  source : P.Admissible B
  target : Q.Admissible C
  comm : ∀ x, C (i x) = h (B x)
  aligned : ∀ x', Q.D x' ∈ j.range → r (Q.L (C x')) = r x'

namespace CompatibleRows

variable {e : P.Embedding Q h i j r p} {B : X →L[ℝ] G} {C : X' →L[ℝ] G'}
    (bc : e.CompatibleRows B C)

include bc

section

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W]

lemma square (x) : Q.augment C (i x) = j.prodMap h (P.augment B x) :=
  Prod.ext (e.eqn x) (bc.comm x)

lemma inj (x') (u : Y × G) (hu : Q.augment C x' = j.prodMap h u) :
    ∃ x, P.augment B x = u ∧ i x = x' := by
  have hd : Q.D x' ∈ j.range := ⟨u.1, (congrArg Prod.fst hu).symm⟩
  have hc : C x' = h u.2 := congrArg Prod.snd hu
  have hr : r x' = 0 := by
    rw [← bc.aligned x' hd, hc, e.gauge, e.annihilates_image]
  obtain ⟨x, rfl⟩ := e.augmented_injective x' hd hr
  exact ⟨x, e.injective_total ((bc.square x).symm.trans hu), rfl⟩

lemma surj (u' : Y' × G') :
    ∃ u x', Q.augment C x' = u' - j.prodMap h u := by
  -- First hit the equation modulo j; then correct gauge using x₂ in relative kernel
  obtain ⟨x₁, h₁, _⟩ := e.augmented_surjective u'.1 0
  obtain ⟨x₂, h₂, hr⟩ := e.augmented_surjective 0 (r (Q.L (u'.2 - C x₁)))
  rw [sub_zero] at h₂
  have hy : u'.1 - Q.D (x₁ + x₂) ∈ j.range := by
    rw [map_add, ← sub_sub, ← neg_sub (Q.D x₁)]
    exact sub_mem (neg_mem h₁) h₂
  have hg : u'.2 - C (x₁ + x₂) ∈ h.range := by
    apply e.gauge_injective
    rw [map_add, ← sub_sub, map_sub _ _ (C x₂), map_sub, bc.aligned _ h₂, hr, sub_self]
  obtain ⟨y, hy⟩ := hy
  obtain ⟨g, hg⟩ := hg
  refine ⟨(y, g), x₁ + x₂, ?_⟩
  have hu : j.prodMap h (y, g) = u' - Q.augment C (x₁ + x₂) := Prod.ext hy hg
  rw [hu, sub_sub_cancel]

lemma quasi : (P.augment B).IsQuasiIso (Q.augment C) i (j.prodMap h) := by
  refine .of_cone bc.square ?_ bc.inj ?_
  · intro x _ hx
    apply e.injective_i
    rw [hx, map_zero]
  · intro u'
    obtain ⟨u, x', hu⟩ := bc.surj u'
    exact ⟨u, x', by rw [hu, add_sub_cancel]⟩

end

-- all real t; affine
omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma seg {B' : X →L[ℝ] G} {C' : X' →L[ℝ] G'} (bc' : e.CompatibleRows B' C') (t : ℝ) :
    e.CompatibleRows ((1 - t) • B + t • B') ((1 - t) • C + t • C') where
  source := bc.source.mix bc'.source _
  target := bc.target.mix bc'.target _
  comm x := by
    change (1 - t) • C (i x) + t • C' (i x) = h ((1 - t) • B x + t • B' x)
    rw [bc.comm, bc'.comm, map_add, map_smul, map_smul]
  aligned x' hx' := by
    change r (Q.L ((1 - t) • C x' + t • C' x')) = _
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, bc.aligned _ hx',
      bc'.aligned _ hx', ← add_smul, sub_add_cancel, one_smul]

end CompatibleRows

/-! ## Building compatible rows -/

variable (e : P.Embedding Q h i j r p)

section
variable (Q i r p)

/-- Convenient coordinates on extra gauge. -/
def rowCoordinates : G' →L[ℝ] G × W :=
  p.prod (r ∘L Q.L)

/-- Pull row onto smaller problem. -/
def pullbackRow (D : X' →L[ℝ] G') : X →L[ℝ] G :=
  p ∘L D ∘L i

/-- Adjust row on larger problem. Keeps p component, sets r L component. -/
def adjustedRow (D : X' →L[ℝ] G') : X' →L[ℝ] G' :=
  (rowCoordinates Q r p).inverse ∘L (p ∘L D).prod r

end

section Coord

include e

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma coords_h (g) : rowCoordinates Q r p (h g) = (g, 0) :=
  Prod.ext (e.left g) (show r (Q.L (h g)) = 0 by rw [e.gauge, e.annihilates_image])

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma coords_injective : Injective (rowCoordinates Q r p) := by
  rw [injective_iff_map_eq_zero]
  intro g' hg'
  obtain ⟨g, rfl⟩ := e.gauge_injective g' (congrArg Prod.snd hg')
  change rowCoordinates Q r p (h g) = 0 at hg'
  rw [e.coords_h] at hg'
  rw [show g = 0 from congrArg Prod.fst hg', map_zero]

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma coords_surjective : Surjective (rowCoordinates Q r p) := by
  rintro ⟨g, w⟩
  obtain ⟨g', hg'⟩ := e.gauge_surjective w
  refine ⟨h (g - p g') + g', ?_⟩
  rw [map_add, e.coords_h]
  exact Prod.ext (sub_add_cancel _ _) ((zero_add _).trans hg')

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
lemma coords_invertible : (rowCoordinates Q r p).IsInvertible := by
  have hi := LinearMap.ker_eq_bot.mpr e.coords_injective
  have hs := LinearMap.range_eq_top.mpr e.coords_surjective
  exact ⟨.ofBijective _ hi hs, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
lemma coords_post (D) (x') :
    rowCoordinates Q r p (adjustedRow Q r p D x') = (p (D x'), r x') :=
  e.coords_invertible.self_apply_inverse _

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma pre_velocity (D) (g) :
    pullbackRow i p D (P.L g) - g = p (D (Q.L (h g)) - h g) := by
  rw [e.gauge, map_sub, e.left]; rfl

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
lemma post_velocity (D) (g') :
    adjustedRow Q r p D (Q.L g') - g' = h (p (D (Q.L g') - g')) := by
  apply e.coords_injective
  rw [map_sub, e.coords_post, e.coords_h, map_sub]
  exact Prod.ext rfl (sub_self _)

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma pre_admissible {D} (hD : Q.Admissible D) : P.Admissible (pullbackRow i p D) := by
  rw [Admissible]
  change IsCompactOperator (fun g => pullbackRow i p D (P.L g) - g)
  simp_rw [e.pre_velocity]
  rw [Admissible] at hD
  exact (hD.comp_clm h).clm_comp p

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
lemma post_admissible {D} (hD : Q.Admissible D) : Q.Admissible (adjustedRow Q r p D) := by
  rw [Admissible]
  change IsCompactOperator (fun g' => adjustedRow Q r p D (Q.L g') - g')
  simp_rw [e.post_velocity]
  rw [Admissible] at hD
  exact (hD.clm_comp p).clm_comp h

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace G'] [CompleteSpace X']
    [CompleteSpace Y'] [CompleteSpace W] in
lemma pre_left {D} (hD : Q.IsLeftInverse D) : P.IsLeftInverse (pullbackRow i p D) := by
  intro g
  rw [← sub_eq_zero, e.pre_velocity, hD, sub_self, map_zero]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
lemma post_left {D} (hD : Q.IsLeftInverse D) : Q.IsLeftInverse (adjustedRow Q r p D) := by
  intro g
  rw [← sub_eq_zero, e.post_velocity, hD, sub_self, map_zero, map_zero]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
lemma rows {D} (hD : Q.Admissible D) :
    e.CompatibleRows (pullbackRow i p D) (adjustedRow Q r p D) where
  source := e.pre_admissible hD
  target := e.post_admissible hD
  comm x := by
    apply e.coords_injective
    rw [e.coords_post, e.coords_h, e.annihilates_image]
    rfl
  aligned x' _ := congrArg Prod.snd (e.coords_post D x')

end Coord

section Continuous

variable {T : Type} [TopologicalSpace T] {D : T → X' →L[ℝ] G'}

omit [CompleteSpace G] [CompleteSpace X] [CompleteSpace G'] [CompleteSpace X'] in
lemma continuous_pre (hD : Continuous D) :
    Continuous (fun t => pullbackRow i p (D t)) :=
  continuous_const.clm_comp (hD.clm_comp continuous_const)

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] in
lemma continuous_post
    {Ps : T → OperatorPair G X Y} {Qs : T → OperatorPair G' X' Y'}
    (es : ∀ t, (Ps t).Embedding (Qs t) h i j r p)
    (hL : Continuous fun t => (Qs t).L) (hD : Continuous D) :
    Continuous (fun t => adjustedRow (Qs t) r p (D t)) := by
  have hc : Continuous (fun t => rowCoordinates (Qs t) r p) :=
    (ContinuousLinearMap.prodL ℝ).continuous.comp
      (continuous_const.prodMk (continuous_const.clm_comp hL))
  have hc' : Continuous (fun t => (rowCoordinates (Qs t) r p).inverse) :=
    continuous_iff_continuousAt.mpr fun t =>
      (((es t).coords_invertible.contDiffAt_map_inverse (n := 1)).continuousAt).comp
        (f := fun t => rowCoordinates (Qs t) r p)
        hc.continuousAt
  exact hc'.clm_comp
    ((ContinuousLinearMap.prodL ℝ).continuous.comp
      ((continuous_const.clm_comp hD).prodMk continuous_const))

end Continuous

/-! ## Transport along isomorphisms -/

variable {P₂ : OperatorPair G X Y} {Q₂ : OperatorPair G' X' Y'}
    (e₂ : P₂.Embedding Q₂ h i j r p)

/-- Naturality square. -/
structure Step (_e : P.Embedding Q h i j r p) (_e₂ : P₂.Embedding Q₂ h i j r p)
    (x : X ≃L[ℝ] X) (y : Y ≃L[ℝ] Y) (g : G ≃L[ℝ] G)
    (x' : X' ≃L[ℝ] X') (y' : Y' ≃L[ℝ] Y') (g' : G' ≃L[ℝ] G') : Prop where
  left : P.Iso P₂ x y g
  right : Q.Iso Q₂ x' y' g'
  vertX : ∀ v, i (x v) = x' (i v)
  vertY : ∀ v, j (y v) = y' (j v)
  vertG : ∀ v, h (g v) = g' (h v)
  shield : (∀ v, r v = 0 → r (x' v) = 0) ∨
    (∀ v, Q.D (Q.L v) ∈ j.range)

variable {e e₂}
    {x : X ≃L[ℝ] X} {y : Y ≃L[ℝ] Y} {g : G ≃L[ℝ] G}
    {x' : X' ≃L[ℝ] X'} {y' : Y' ≃L[ℝ] Y'} {g' : G' ≃L[ℝ] G'}

-- Can move any row through a pair of equivalences
omit [CompleteSpace G] [CompleteSpace X] in
private lemma exists_push (x : X ≃L[ℝ] X) (g : G ≃L[ℝ] G) (B : X →L[ℝ] G) :
    ∃ B₂ : X →L[ℝ] G, ∀ v, B₂ (x v) = g (B v) :=
  ⟨g.toContinuousLinearMap ∘L B ∘L x.symm.toContinuousLinearMap, fun v =>
    show g (B (x.symm (x v))) = _ by rw [x.symm_apply_apply]⟩

omit [CompleteSpace Y] [CompleteSpace Y'] [CompleteSpace W] [CompleteSpace G] [CompleteSpace X]
    [CompleteSpace G'] [CompleteSpace X'] in
lemma Step.shift {B : X →L[ℝ] G} {C : X' →L[ℝ] G'}
    (s : e.Step e₂ x y g x' y' g') (bc : e.CompatibleRows B C) :
    ∃ B₂ C₂, e₂.CompatibleRows B₂ C₂ ∧ (∀ v, B₂ (x v) = g (B v)) ∧ (∀ v, C₂ (x' v) = g' (C v)) := by
  obtain ⟨B₂, hB⟩ := exists_push x g B
  obtain ⟨C₂, hC⟩ := exists_push x' g' C
  refine ⟨B₂, C₂, ⟨s.left.adm bc.source hB, s.right.adm bc.target hC, ?_, ?_⟩, hB, hC⟩
  · intro v
    obtain ⟨v, rfl⟩ := x.surjective v
    rw [s.vertX, hC, bc.comm, hB, s.vertG]
  · intro v hv
    obtain ⟨v, rfl⟩ := x'.surjective v
    obtain ⟨u, hu⟩ := hv
    obtain ⟨u, rfl⟩ := y.surjective u
    have hd : Q.D v ∈ j.range := by
      refine ⟨u, y'.injective ?_⟩
      change y' (j u) = _
      rw [← s.vertY, ← s.right.eqn]
      exact hu
    rw [hC, s.right.gauge, ← sub_eq_zero, ← map_sub, ← map_sub]
    have hk : r (Q.L (C v) - v) = 0 := by
      rw [map_sub, bc.aligned _ hd, sub_self]
    -- hk is the alignment needed; we must ensure it's preserved by x'.
    -- Under the second alternative, use relative injectivity.
    rcases s.shield with hs | hs
    · exact hs _ hk
    · obtain ⟨w, hw⟩ := e.augmented_injective (Q.L (C v) - v) (by rw [map_sub]; exact sub_mem (hs _) hd) hk
      change i w = _ at hw
      rw [← hw, ← s.vertX, e₂.annihilates_image]

end Embedding
end Yamabe.Gauge.OperatorPair

end

end

end OAI
