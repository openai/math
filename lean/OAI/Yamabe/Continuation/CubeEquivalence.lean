module
public import OAI.Yamabe.Continuation.ConstrainedMaps

namespace OAI

/-!
# Equivalences on pinned mapping spaces

Cubical currying with prescribed boundary and pair quotients.
-/

public section
noncomputable section
namespace Yamabe.Continuation.RationalCohomology.RelativeMap
open Topology Set unitInterval

variable {X : Type*}

/-- Boundary after taking the product pair with `(I, {0, 1})`. -/
@[expose] def side (S : Set X) : Set (X × I) :=
  {p | p.1 ∈ S ∨ p.2 ∈ ({0, 1} : Set I)}

abbrev side3 : Set ((I × I) × I) := side (side {(0 : I), 1})
abbrev side4 : Set (((I × I) × I) × I) := side side3

variable [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Curry on pairs with compact-open topology. -/
theorem curry (S : Set X) (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    Nonempty (RelativeMap (side S) G ≃ₜ* RelativeMap S (Loop G)) := by
  let cur (f : RelativeMap (side S) G) (x : X) : Loop G :=
    ⟨⟨fun t => f (x, t), f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ ht => f.pin _ (Or.inr ht)⟩
  let cur' (f : RelativeMap (side S) G) : RelativeMap S (Loop G) :=
    ⟨⟨cur f, continuous_of_uncurry f.continuous⟩,
      fun _ hx => RelativeMap.ext fun _ => f.pin _ (Or.inl hx)⟩
  let uncur (f : RelativeMap S (Loop G)) : RelativeMap (side S) G :=
    ⟨⟨fun p => f p.1 p.2, (f.continuous.comp continuous_fst).eval continuous_snd⟩, by
      rintro ⟨x, t⟩ (hx | ht)
      · change f x t = 1
        rw [f.pin _ hx]
        rfl
      · exact (f x).pin t ht⟩
  exact ⟨{
    toFun := cur'
    invFun := uncur
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_of_uncurry (continuous_of_uncurry
      (show Continuous (fun p : (RelativeMap (side S) G × X) × I => p.1.1 (p.1.2, p.2))
       from continuous_fst.fst.eval (continuous_fst.snd.prodMk continuous_snd)))
    continuous_invFun := continuous_of_uncurry
      (show Continuous (fun p : RelativeMap S (Loop G) × X × I => p.1 p.2.1 p.2.2)
       from (continuous_fst.eval continuous_snd.fst).eval continuous_snd.snd)
  }⟩

theorem cube (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    Nonempty (RelativeMap side4 G ≃ₜ* Loop (Loop (Loop (Loop G)))) := by
  exact ⟨((curry _ _).some.trans (curry _ _).some).trans (curry _ _).some⟩

/-- Product of targets. -/
theorem prod (S : Set X) (G H : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [TopologicalSpace H] [Group H] [IsTopologicalGroup H] :
    Nonempty (RelativeMap S (G × H) ≃ₜ* RelativeMap S G × RelativeMap S H) :=
  ⟨{
    toFun := fun f =>
      (⟨⟨_, f.continuous.fst⟩, fun x hx => congrArg Prod.fst (f.pin x hx)⟩,
        ⟨⟨_, f.continuous.snd⟩, fun x hx => congrArg Prod.snd (f.pin x hx)⟩)
    invFun := fun p =>
      ⟨⟨_, p.1.continuous.prodMk p.2.continuous⟩,
        fun x hx => Prod.ext (p.1.pin x hx) (p.2.pin x hx)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun :=
      (continuous_of_uncurry continuous_eval.fst).prodMk
        (continuous_of_uncurry continuous_eval.snd)
    continuous_invFun := continuous_of_uncurry (
      (continuous_fst.fst.eval continuous_snd).prodMk (continuous_fst.snd.eval continuous_snd))
  }⟩

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- If `Y` collapses `S` to a point, maps sending that point to the
identity are the same as maps pinned on `S`. -/
theorem collapse {S : Set X} {q : X → Y} {y : Y}
    (hq : Continuous q) (hs : Function.Surjective q)
    (hS : ∀ x, q x = y ↔ x ∈ S)
    (hi : Set.InjOn q Sᶜ)
    (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    Nonempty (BasedMap y G ≃ₜ* RelativeMap S G) := by
  have hs' := hs
  choose r hr using hs'
  have invr (f : RelativeMap S G) (x : X) : f (r (q x)) = f x := by
    by_cases h : q x = y
    · rw [f.pin _ ((hS _).mp ((hr _).trans h)), f.pin _ ((hS _).mp h)]
    rw [hi (fun hs => h ((hr _).symm.trans ((hS _).mpr hs)))
      (fun hs => h ((hS _).mpr hs)) (hr (q x))]
  have cr : Continuous fun p : RelativeMap S G × Y => p.1 (r p.2) := by
    have hp : IsProperMap (Prod.map (id : RelativeMap S G → _) q) :=
      isProperMap_id.prodMap hq.isProperMap
    apply (hp.isClosedMap.isQuotientMap hp.continuous
      (Function.surjective_id.prodMap hs)).continuous_iff.mpr
    exact continuous_eval.congr (fun p => (invr p.1 p.2).symm)
  exact ⟨{
    toFun := fun f => ⟨⟨_, f.continuous.comp hq⟩,
      fun _ h => f.pin _ ((hS _).mpr h)⟩
    invFun := fun f =>
      ⟨⟨fun x => f (r x), cr.comp ((continuous_const (y := f)).prodMk continuous_id)⟩,
        by rintro _ rfl; exact f.pin _ ((hS _).mp (hr _))⟩
    left_inv := fun f => RelativeMap.ext fun x => congrArg f (hr x)
    right_inv := fun f => RelativeMap.ext (invr f)
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_of_uncurry (continuous_fst.eval (hq.comp continuous_snd))
    continuous_invFun := continuous_of_uncurry cr
  }⟩

/-- Version of collapse given only a homeomorphism on complements. -/
theorem collapse_open {S : Set X} {y : Y} {Z : Type*} [TopologicalSpace Z]
    {i : Z → X} {j : Z → Y}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hS : range i = Sᶜ) (hy : range j = {y}ᶜ) (hne : S.Nonempty)
    (G : Type*) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    Nonempty (BasedMap y G ≃ₜ* RelativeMap S G) := by
  let q := Function.extend i j (fun _ => y)
  have qi (z) : q (i z) = j z := hi.injective.extend_apply ..
  have qs (x) (hx : x ∉ range i) : q x = y := Function.extend_apply' _ _ _ hx
  have image (U : Set Y) (hyU : y ∉ U) : q ⁻¹' U = i '' (j ⁻¹' U) := by
    ext x; constructor
    · intro h
      change q x ∈ U at h
      by_cases hx : x ∈ range i
      · obtain ⟨z, rfl⟩ := hx
        rw [qi z] at h
        exact ⟨z, h, rfl⟩
      · rw [qs x hx] at h
        contradiction
    · rintro ⟨z, h, rfl⟩
      change q (i z) ∈ U
      exact (qi z).symm ▸ (show j z ∈ U from h)
  apply collapse (q := q)
  · rw [continuous_def]
    intro U hU
    by_cases hyU : y ∈ U
    · rw [← isClosed_compl_iff, ← preimage_compl, image _ (not_not.mpr hyU)]
      apply IsCompact.isClosed
      rw [← hi.isCompact_iff, hj.isCompact_iff, image_preimage_eq_inter_range, hy,
        inter_eq_left.mpr]
      · exact hU.isClosed_compl.isCompact
      · exact compl_subset_compl.mpr (singleton_subset_iff.mpr hyU)
    · rw [image U hyU]
      exact hi.isOpenMap _ (hU.preimage hj.continuous)
  · intro b
    by_cases h : b = y
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, (qs _ (hS.symm ▸ (not_not.mpr hx : x ∉ Sᶜ))).trans h.symm⟩
    · obtain ⟨z, rfl⟩ : b ∈ range j := by rw [hy]; exact h
      exact ⟨_, qi z⟩
  · intro x
    have t := image {y}ᶜ (not_not.mpr (mem_singleton y))
    rw [← hy, preimage_range, image_univ, hS, hy,
      preimage_compl, compl_inj_iff] at t
    exact Set.ext_iff.mp t x
  · rw [← hS]
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    rw [qi, qi]
    exact fun h => congrArg i (hj.injective h)

end Yamabe.Continuation.RationalCohomology.RelativeMap

end

end

end OAI
