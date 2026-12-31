module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Proximity
public import OAI.NumberTheory.Langlands.LatticeModifications.StampKey
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.LatticeModifications.Ratio

/-! # Counting unrollings at a fixed atlas point -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {a t u : ℕ} {l : ℕ∞}

variable (d : uBranch p k σ w ⊤ ⊤ (baseAlg k))

lemma fullStamp (i : J p k n σ) : i.Stamp ⊤ ⊤ :=
  let ⟨n,h⟩ := i.gauge.exists_bounded
  ⟨n.toNat,h.weaken (by omega),le_top⟩

def reel (i : J p k n σ) : uBranch p k σ w ⊤ ⊤ (baseAlg k) :=
  ⟨_, mem_stampData (fullStamp i) d⟩

lemma reel_marker (i : J p k n σ) :
    (fullMarker ..).app (reel d i) = J.point _ i⁻¹ * (fullMarker ..).app d :=
  (witness_stampData (fullStamp i) (full_witness d)).full_key

lemma reel_range (d' : uBranch p k σ w ⊤ ⊤ (baseAlg k))
    (e : (atlas ..).app d = (atlas ..).app d') : ∃ i, reel d i = d' := by
  obtain ⟨j,h⟩ := ratio e
  refine ⟨j⁻¹, full_ext e ?_⟩
  rw [reel_marker, inv_inv, J.point_eq]
  have := J.map_id (k := k) j
  rw [show J.map (algebraMap k (baseAlg k)) j = j from this]
  exact h

lemma reel_congr (r : MarkRange w a t l) (i : J p k n σ)
    (hd : (marked.piece p k σ w a).mem ((result ..).app d)) :
    shed t l (reel d i) = shed t l d ↔ i ∈ J.congruence p k n σ t := by
  rw [eq_comm, shed_eq_iff (d' := reel d i) r hd rfl i⁻¹ (reel_marker ..), Subgroup.inv_mem_iff]

private lemma reel_atlas (i : J p k n σ) :
    (atlas ..).app (reel d i) = (atlas ..).app d := rfl

lemma reel_congr₂ (r : MarkRange w a t l) (i j : J p k n σ)
    (hd : (marked.piece p k σ w a).mem ((result ..).app (reel d i))) :
    shed t l (reel d i) = shed t l (reel d j) ↔ i⁻¹*j ∈ J.congruence p k n σ t := by
  rw [← Subgroup.inv_mem_iff]
  exact shed_eq_iff (d' := reel d j) r hd ((reel_atlas d i).trans (reel_atlas d j).symm) (i⁻¹*j)⁻¹ (by
    rw [reel_marker,reel_marker,mul_inv_rev,inv_inv,map_mul,mul_assoc,map_inv, map_inv,
      mul_inv_cancel_left])

variable [IsAlgClosed k] [PointMarkerAPI p k n E] [MarkerAPI p k n E]
  {x : pt k ⟶ marked p k σ w}

private lemma reel_project (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
    (y : over t l x (baseAlg k))
    (e : (project ..).app y = (atlas ..).app (shed t l d)) :
    ∃ i, shed t l (reel d i) = y.val.1 := by
  obtain ⟨z,hz,h⟩ := (MarkerAPI.atlas_cart hx r le_top).exists_app ((atlas ..).app d) y e.symm
  obtain ⟨q,hq⟩ := PointMarkerAPI.lift_full (K := k) (r.increase le_top) z.val.1
    (by rw [z.property]; exact hx _)
  obtain ⟨i,rfl⟩ := reel_range d q (by
    change (atlas ..).app z.val.1 = _ at hz
    rw [← hz, ← hq, ← Space.comp_app, lower_atlas,
      returnLeg.lower_refl, Category.comp_id])
  refine ⟨i, ?_⟩
  rw [← h]
  change _ = (lower ..).app z.val.1
  rw [← hq, ← Space.comp_app, lower_lower]

lemma reel_card (r : MarkRange w a t l) (hx : marked.MapsBounded x a)
    (S : Subgroup (J p k n σ)) {P : over t l x (baseAlg k) → Prop}
    (e : ∀ y, P y → (project ..).app y = (atlas ..).app (shed t l d))
    (h : ∀ i, (∃ y, shed t l (reel d i) = y.val.1 ∧ P y) ↔ i ∈ S) :
    Nat.card { y // P y } = (J.congruence p k n σ t).relIndex S := by
  let C := { y // P y }
  let Q := S ⧸ (J.congruence p k n σ t).subgroupOf S
  have ex (y : C) : ∃ i : S, shed t l (reel d i) = y.val.val.1 := by
    obtain ⟨i,hi⟩ := reel_project d r hx y.val (e _ y.property)
    exact ⟨⟨i,(h i).mp ⟨y.val,hi,y.property⟩⟩,hi⟩
  choose g hg using ex
  let f : C → Q := fun y => g y
  have eq (y : C) (i : S) : f y = (i : Q) ↔ y.val.val.1 = shed t l (reel d i) := by
    rw [← hg]
    refine QuotientGroup.eq.trans (reel_congr₂ d r _ _ ?_).symm
    change (marked.piece p k σ w a).mem ((result ..).app (shed t l (reel d (g y))))
    rw [hg,y.val.property]; exact hx _
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun {y z} h => ?_, ?_⟩)
  · exact Subtype.ext (Subtype.ext (Prod.ext (((eq y (g z)).mp h).trans (hg z)) rfl))
  · intro q
    obtain ⟨i,rfl⟩ := Quotient.exists_rep q
    obtain ⟨y,hy,s⟩ := (h _).mpr i.property
    exact ⟨⟨y,s⟩,(eq _ i).mpr hy.symm⟩

lemma refine_card (r : MarkRange w a t l) (r' : MarkRange w a u l)
    (le : (t : ℕ∞) ≤ u) (hx : marked.MapsBounded x a) (z : over t l x (baseAlg k)) :
    Nat.card { y // (lowerOver x le (le_refl l)).app y = z } =
      (J.congruence p k n σ u).relIndex (J.congruence p k n σ t) := by
  obtain ⟨g,h⟩ := PointMarkerAPI.lift_full (K := k) r z.val.1 (by rw [z.property]; exact hx _)
  change shed t l g = _ at h
  refine reel_card g r' hx _ ?_ ?_
  · intro y hy
    rw [← hy] at h
    change _ = (lower ..).app _ at h
    have := congrArg (atlas ..).app h.symm
    rw [← Space.comp_app, lower_atlas, returnLeg.lower_refl, Category.comp_id] at this
    exact this
  · intro i
    rw [← reel_congr g r i, h]
    · rw [show shed t l (reel g i) =
            (lower p k σ w le le_rfl).app (shed u l (reel g i)) by
          unfold shed; rw [← Space.comp_app,lower_lower]]
      constructor
      · rintro ⟨y,e,rfl⟩
        rw [e]; rfl
      · intro e
        refine ⟨⟨(_,default),?_⟩, rfl, Subtype.ext (Prod.ext e rfl)⟩
        exact (congrArg (result ..).app e).trans z.property
    · change (marked.piece p k σ w a).mem ((result ..).app (shed t l g))
      rw [h,z.property]; exact hx _

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
