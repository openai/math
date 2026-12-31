module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dial.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Widening horizontal prices in an ordinary chamber

`Dial.covers`.

First choose a finite list of valid-width vectors whose convex hull
interior covers the given compact set. Also append prescribed vectors.
Nudge all away from their sum to make every original vector obtainable
with strictly positive rational coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter Topology Lab
namespace Dial
variable {R : Roster} {S : Shape R}
abbrev Plane (S : Shape R) := S.Panel → ℝ

variable {ι : Type} [Fintype ι]

def withColumns (p : ι → Plane S) : Dial S ι := ⟨{
  toFun x := ∑ i, x i • p i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]
}⟩

lemma opens (S : Shape R) : IsOpen {x : Plane S | S.ValidWidth x} := by
  rw [isOpen_iff_mem_nhds]
  intro x (h : S.ValidWidth x)
  change ∀ᶠ y in 𝓝 x, ∀ i, S.SlotWidth i fun j => y ⟨i,j⟩
  rw [eventually_all]
  intro i
  exact (show ContinuousAt (fun (y : Plane S) j => y ⟨i,j⟩) x from
     (continuous_pi fun _ => continuous_apply _).continuousAt).eventually
    (h i).eventually

private lemma select
    (K : Set (Plane S)) (hK : IsCompact K) (h : ∀ x ∈ K, S.ValidWidth x)
    (W : Finset (Plane S)) (hw : ∀ x ∈ W, S.ValidWidth x) :
    ∃ u : Finset (Plane S), W ⊆ u ∧ (∀ x ∈ u, S.ValidWidth x) ∧
      K ⊆ interior (convexHull ℝ ↑u) := by
  classical
  choose f hf hv using fun x : K => exists_mem_interior_convexHull_affineBasis
    ((opens S).mem_nhds (h x.val x.prop))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun x => interior (convexHull ℝ (Set.range (f x))))
    (fun _ => isOpen_interior) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hf _⟩)
  refine ⟨W ∪ t.biUnion (fun i => (Set.finite_range (f i)).toFinset),
    Finset.subset_union_left, ?_, ht.trans ?_⟩
  · simp only [Finset.mem_union, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    rintro x (hx | ⟨i,_,hx⟩)
    · exact hw x hx
    exact hv i (subset_convexHull _ _ hx)
  · apply Set.iUnion₂_subset
    intro i hi
    apply interior_mono
    apply convexHull_mono
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    exact Or.inr ⟨i,hi,hx⟩

private lemma plus {x y : Plane S} (hx : S.ValidWidth x) (hy : S.ValidWidth y) :
    S.ValidWidth (x+y) :=
  hx.partialWidth.add_full hy

lemma columns_pos (p : ι → Plane S) (h : ∀ i, S.ValidWidth (p i))
    {x : ι → ℝ} (hx : 0 ≤ x) (hn : x ≠ 0) :
    S.ValidWidth ((withColumns p).width x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! c; exact hn (funext c)
  have hsum (t : Finset ι) : S.ValidWidth (x i • p i + ∑ j ∈ t, x j • p j) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, add_zero]; exact (h i).smul ((hx i).lt_of_ne hi.symm)
    | @insert j t _ ih =>
      rw [Finset.sum_insert (by assumption), add_left_comm]
      rcases eq_or_ne (x j) 0 with e | e
      · rwa [e, zero_smul, zero_add]
      exact plus ((h j).smul ((hx j).lt_of_ne e.symm)) ih
  have := hsum (Finset.univ.erase i)
  rwa [Finset.add_sum_erase _ (fun j => x j • p j) (Finset.mem_univ _)] at this

private def move (p : ι → Plane S) (r : ℝ) (i : ι) : Plane S :=
  p i - (r / (1 + Fintype.card ι * r)) • (∑ j, p j)

private lemma spread_valid (p : ι → Plane S) (h : ∀ i, S.ValidWidth (p i)) :
    ∃ r : ℚ, 0 < r ∧ ∀ i, S.ValidWidth (move p r i) := by
  have hm : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, S.ValidWidth (move p r i) := by
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun r => move p r i) 0 := by
      unfold move
      fun_prop (disch := simp)
    exact hc.eventually ((opens S).mem_nhds (by simpa [move] using h i))
  obtain ⟨δ,hδ,e⟩ := Metric.eventually_nhds_iff.mp hm
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hδ
  exact ⟨r,by exact_mod_cast hr,e (by rwa [Real.dist_eq,sub_zero,abs_of_pos hr])⟩

private lemma cancels (p : ι → Plane S) (r : ℝ) (hr : 0 < r) :
    r • ∑ j, move p r j = (r / (1 + Fintype.card ι * r)) • ∑ j, p j := by
  simp only [move, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, ← mul_smul, ← sub_smul]
  congr 1
  have hn : (1 + (Fintype.card ι : ℝ) * r) ≠ 0 := by positivity
  field_simp
  ring

private def box (ι : Type) (r : ℝ) : Set (ι → ℝ) :=
  Set.Icc (fun _ => r) (fun _ => r+1)

private lemma spread_hits (p : ι → Plane S) (r : ℚ) (hr : 0 < r) (i : ι) :
    ∃ x : ι → ℚ, qr x ∈ box ι r ∧ (withColumns (move p r)).width (qr x) = p i := by
  classical
  refine ⟨fun j => r + if i = j then 1 else 0, ?_, ?_⟩
  · constructor <;> intro j <;> by_cases e : i = j <;> simp [e]
  · change ∑ j, ((r + if i = j then 1 else 0 : ℚ) : ℝ) • move p r j = _
    simp only [Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero,
      add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, cancels p r (by exact_mod_cast hr)]
    rw [show (∑ j, (if i = j then (1 : ℝ) else 0) • move p r j) = move p r i by
      simp [ite_smul]]
    unfold move
    exact add_sub_cancel _ _

private lemma valid_of_surj [Nonempty ι] (p : ι → Plane S)
    (h : ∀ i, S.ValidWidth (p i))
    (surj : Function.Surjective (withColumns p).width) :
    (withColumns p).Valid := by
  let w : S.Panel → ℚ := fun j => principalWidth j.2
  have eq : qr w = S.principal := funext fun j => Rat.cast_natCast _
  refine ⟨inferInstance, columns_pos p h, w, eq ▸ S.valid_principal, surj (qr w)⟩

/-- Simultaneous strictly-positive coverage by a valid dial. Covers all widths
in a compact set of ordinary-chamber widths, with uniform lift bounds.
For any finite list of prescribed widths even gives rational coordinates,
as suitable for `Dial.Includes`. -/
lemma covers (K : Set (Plane S)) (hK : IsCompact K) (h : ∀ x ∈ K, S.ValidWidth x)
    (W : Finset (Plane S)) (hw : ∀ x ∈ W, S.ValidWidth x) :
    ∃ (σ : Type) (_ : Finite σ) (d : Dial S σ), d.Valid ∧ Function.Surjective d.width ∧
      (∃ r : ℝ, 0 < r ∧ ∀ w ∈ K, ∃ x : σ → ℝ, (∀ i, x i ∈ Set.Icc r (r+1)) ∧ d.width x = w) ∧
      ∀ w ∈ W, ∃ x : σ → ℚ, (∀ i, 0 < x i) ∧ d.width (qr x) = w := by
  classical
  have pr := S.valid_principal
  obtain ⟨u,sub,v,inter⟩ := select (insert S.principal K) (hK.insert _)
    (Set.forall_mem_insert.mpr ⟨pr,h⟩) (insert S.principal W)
    (by simpa [pr] using hw)
  have : Nonempty (↥u) := ⟨⟨_,sub (Finset.mem_insert_self _ _)⟩⟩
  let p : (↥u) → Plane S := fun i => i.1
  obtain ⟨r,hr,hvalid⟩ := spread_valid p fun i => v _ i.2
  let d := withColumns (move p r)
  have inc : convexHull ℝ (↑u : Set (Plane S)) ⊆ d.width '' (box _ r) := by
    apply convexHull_min _ (Convex.linear_image (convex_Icc _ _) d.width)
    intro w hw
    obtain ⟨x,hx,eq⟩ := spread_hits p r hr ⟨w,hw⟩
    exact ⟨_,hx,eq⟩
  have surj : Function.Surjective d.width := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    exact ⟨_, interior_mono (inc.trans (Set.image_subset_range _ _))
      (inter (Set.mem_insert _ _))⟩
  refine ⟨_,inferInstance,d,valid_of_surj _ hvalid surj,surj,
    ⟨r, by exact_mod_cast hr, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨x,hx,eq⟩ := inc (interior_subset (inter (Set.mem_insert_of_mem _ hw)))
    exact ⟨x,fun i => ⟨hx.1 i,hx.2 i⟩,eq⟩
  · intro w hw
    obtain ⟨x,hx,eq⟩ := spread_hits p r hr ⟨w,sub (Finset.mem_insert_of_mem hw)⟩
    refine ⟨x,fun i => hr.trans_le ?_,eq⟩
    exact_mod_cast (show (r : ℝ) ≤ x i from hx.1 i)

/-- How to translate the rational realizations of a width list
into an `Includes` relation with interior images. -/
lemma includes_of_columns {σ τ : Type} [Finite σ] [DecidableEq σ] {d : Dial S σ}
    {e : Dial S τ} (he : e.Valid)
    (h : ∀ i, ∃ y : τ → ℚ, (∀ j, 0 < y j) ∧ e.width (qr y) = d.width (Pi.single i 1)) :
    ∃ f, d.Includes e f ∧ ∀ x, 0 ≤ x → x ≠ 0 → ∀ j, 0 < rx f x j := by
  let := Fintype.ofFinite σ
  choose y yp ye using h
  let f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ) := {
    toFun x := ∑ i, x i • y i
    map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
    map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]
  }
  have one (i : σ) : rx f (Pi.single i 1) = qr (y i) := by
    rw [show Pi.single i (1 : ℝ) = qr (Pi.single i 1) from by
      ext j; by_cases g : j = i <;> simp [g], rx_qr]
    congr 1
    simp [f, Pi.single_apply, ite_smul]
  have split (x : σ → ℝ) : x = ∑ i, x i • Pi.single i 1 := by
    ext j; simp [Pi.single_apply]
  have expands (x : σ → ℝ) : rx f x = ∑ i, x i • qr (y i) := by
    conv => lhs; rw [split x]
    simp only [map_sum, map_smul, one]
  have pos (x : σ → ℝ) (hx : 0 ≤ x) (hn : x ≠ 0) (j : τ) : 0 < rx f x j := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! c; exact hn (funext c)
    have hq (l : σ) : 0 < qr (y l) j := show 0 < (y l j : ℝ) by exact_mod_cast yp l j
    rw [expands, Finset.sum_apply]
    exact Finset.sum_pos' (fun l _ => smul_nonneg (hx l) (hq l).le)
      ⟨i,Finset.mem_univ i,smul_pos ((hx i).lt_of_ne hi.symm) (hq i)⟩
  refine ⟨f,⟨?_,?_,?_⟩,pos⟩
  · intro x hx
    rcases eq_or_ne x 0 with rfl | hn
    · simp
    exact fun j => (pos x hx hn j).le
  · intro x hx hn e'
    exact (pos x hx hn he.nonempty.some).ne' (congrFun e' _)
  · intro x
    rw [expands]
    conv => rhs; rw [split x]
    simp only [map_sum,map_smul,ye]

end Dial
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
