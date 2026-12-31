module

public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Copy
import OAI.NumberTheory.Langlands.Tensor.Price.Tensor
import OAI.NumberTheory.Langlands.Tensor.Width.Patch
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! # Assembly: Width API -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.Width

open Classical Finset

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private lemma reduce {s : Finset E} (hs : s.Nonempty) :
    ∃ (V : Submodule ℝ E) (g : V →ᵃ[ℝ] E) (t : Finset V),
      t.image g = s ∧ Isometry g ∧ meanWidth s = meanWidth t ∧
        (0 : V) ∈ interior (convexHull ℝ (t : Set V)) := by
  let K := convexHull ℝ (s : Set E)
  let A := affineSpan ℝ K
  let V := A.direction
  have hn : K.Nonempty := hs.to_set.mono (subset_convexHull ..)
  obtain ⟨_,(p : A),hp,_⟩ := hn.intrinsicInterior (convex_convexHull ..)
  let g : V →ᵃ[ℝ] E := V.subtype.toAffineMap + AffineMap.const ℝ V (p : E)
  have hi : Isometry g := Isometry.of_dist_eq fun x y =>
    (dist_add_right (x:E) (y:E) p)
  have bij : Set.BijOn g (g ⁻¹' (s : Set E)) (s : Set E) := by
    refine ⟨fun _ h => h, hi.injective.injOn, fun x hx => ?_⟩
    have hx' : x ∈ A := subset_affineSpan _ _ (subset_convexHull _ _ hx)
    let v : V := ⟨x - p, AffineSubspace.vsub_mem_direction hx' p.2⟩
    have gv : g v = x := sub_add_cancel _ _
    exact ⟨v, show g v ∈ s by rw [gv]; exact hx, gv⟩
  let t := s.preimage g bij.injOn
  have e : t.image g = s := image_preimage_of_bij _ _ bij
  refine ⟨V,g,t,e,hi,?_,?_⟩
  · have agg : (t.image V.subtypeₗᵢ).image (· + (p:E)) = s := by
      rw [image_image]
      exact e
    exact (congrArg meanWidth agg.symm).trans
      ((meanWidth_translate _ _).trans (meanWidth_image_isometry _ _))
  · have hK : g '' convexHull ℝ (t : Set V) = K := by
      rw [AffineMap.image_convexHull, ← coe_image, e]
    have pre : g ⁻¹' K = convexHull ℝ (t : Set V) :=
      (congrArg (g ⁻¹' ·) hK.symm).trans (Set.preimage_image_eq _ hi.injective)
    rw [← pre, mem_interior_iff_mem_nhds]
    let f : V → A := fun x => ⟨g x, AffineSubspace.vadd_mem_of_mem_direction x.2 p.2⟩
    have f0 : f 0 = p := Subtype.ext (zero_add _)
    have cf : Continuous f := hi.continuous.subtype_mk _
    change f ⁻¹' (Subtype.val ⁻¹' K) ∈ _
    apply cf.continuousAt.preimage_mem_nhds
    rw [f0]
    exact mem_interior_iff_mem_nhds.mp hp

variable {X K : Type} [Field K] {p : Price X K} {τ} [PlacementAPI]

private lemma width_cv {I : Type} (hp : p.Law τ) (hz : τ.side = 0)
    (s : Finset I) (x y z : I → X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1)
    (h₁ : ∀ i, p.gap τ (x i) (z i) = b * p.gap τ (x i) (y i))
    (h₂ : ∀ i, p.gap τ (z i) (y i) = a * p.gap τ (x i) (y i)) :
    p.width τ (s.image z) ≤ a * p.width τ (s.image x) + b * p.width τ (s.image y) := by
  rcases s.eq_empty_or_nonempty with rfl|ns
  · simp
  have h := hp.eval_convex hz (Format.diag s ns) (fun _ : Bool => 1) x y z ha hb ab h₁ h₂
  simp only [Format.map_diag, hp.diag_bit, hz, add_zero] at h
  rw [← WithBot.coe_mul, ← WithBot.coe_mul, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← mul_assoc, ← mul_assoc b, ← add_mul] at h
  exact (mul_le_mul_iff_of_pos_right (Real.log_pos (by norm_num))).mp h

omit [PlacementAPI] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma fraction [NormedSpace ℝ E] (x y : E)
    {a b : ℝ} (hb : 0 ≤ b) (ab : a+b=1) :
    dist x (a • x + b • y) = b * dist x y := by
  have e : a • x + b • x = x := by rw [← add_smul, ab, one_smul]
  nth_rw 1 [← e]
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hb]

private lemma patch [ScoreAPI] [DecidableEq E] (hp : p.Law τ) (hz : τ.side = 0)
    (f : E → X) {S : Set E} (cv : Convex ℝ S)
    (d : ∀ x ∈ S, ∀ y ∈ S, p.gap τ (f x) (f y) = dist x y) :
    Patch S (fun s => p.width τ (s.image f)) where
  cv := cv
  pair := by
    intro x y hx hy
    rw [image_insert,image_singleton]
    exact d _ hx _ hy
  triple := by
    intro x y z hx hy hz'
    have h := hp.width_triangle_le (f x) (f y) (f z)
    rw [hz,d _ hx _ hy,d _ hy _ hz',d _ hz' _ hx] at h
    rw [image_insert,image_insert,image_singleton,meanWidth_triple]
    linarith
  empty := by simp
  mono h := hp.width_mono hz (image_subset_image h)
  union := by
    intro s t u hu hs ht
    have sub : u.image f ⊆ s.image f ∩ t.image f :=
      subset_inter (image_subset_image hs) (image_subset_image ht)
    rw [image_union]
    refine le_trans (add_le_add le_rfl (hp.width_mono hz sub)) ?_
    exact hp.width_submodular hz _ _ ((hu.image f).mono sub)
  mix := by
    intro s t u hs ht a b ha hb ab h
    have h' (i : u) : ∃ x y, (x ∈ s ∧ y ∈ t ∧ (i:E) = a • x + b • y) := by
      obtain ⟨x,hx,y,hy,e⟩ := h i i.2
      exact ⟨x,y,hx,hy,e⟩
    choose x y hx hy he using h'
    have hi (i : u) : (i:E) ∈ S := by
      rw [he i]
      exact cv (hs (hx i)) (ht (hy i)) ha hb ab
    have dxy (i : u) := d _ (hs (hx i)) _ (ht (hy i))
    have eq : u.attach.image (f ∘ Subtype.val) = u.image f := by
      rw [← image_image, attach_image_val]
    rw [← eq]
    refine le_trans (width_cv hp hz u.attach (f ∘ x) (f ∘ y) _ ha hb ab ?_ ?_) ?_
    · intro i; dsimp
      rw [d _ (hs (hx i)) _ (hi i), dxy, he i, fraction _ _ hb ab]
    · intro i; dsimp
      rw [d _ (hi i) _ (ht (hy i)), dxy, he i, dist_comm, add_comm,
        fraction _ _ ha ((add_comm ..).trans ab), dist_comm]
    · rw [← image_image, ← image_image]
      refine add_le_add (mul_le_mul_of_nonneg_left (hp.width_mono hz (image_subset_image ?_)) ha)
        (mul_le_mul_of_nonneg_left (hp.width_mono hz (image_subset_image ?_)) hb)
      · exact image_subset_iff.mpr fun i _ => hx i
      · exact image_subset_iff.mpr fun i _ => hy i

public theorem assembly [ScoreAPI] : WidthAPI where
  width_eq_patch := by
    intro X K _ p τ hp hz E _ _ _ f S cv d s hs
    rcases s.eq_empty_or_nonempty with rfl|ns
    · simp
    obtain ⟨V,g,t,e,iso,me,h0⟩ := reduce ns
    have hin : convexHull ℝ (t : Set V) ⊆ g ⁻¹' S := by
      rw [← Set.image_subset_iff, g.image_convexHull, ← coe_image,e]
      exact convexHull_min hs cv
    rw [me,← e,image_image]
    have nt : t.Nonempty := Finset.image_nonempty.mp (by rwa [e])
    exact (patch hp hz (f ∘ g) (convex_convexHull ..)
      (fun _ hx _ hy => (d _ (hin hx) _ (hin hy)).trans (iso.dist_eq _ _))).eq
        h0 nt (subset_convexHull ..) (interior_subset h0)

end OAI.NumberTheory.Langlands.Tensor.Width
