module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Coordinates

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.GL

open Filter Topology
open XL.Auto GL2
variable {R : Type*} [CommRing R]

def integral (s : Subring R) : Subgroup (GL2 R) where
  carrier := {x | x.a ∈ s ∧ x.b ∈ s ∧ x.c ∈ s ∧ x.d ∈ s ∧ invdet x ∈ s}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨a,b,c,d,i⟩ ⟨e,f,g,h,j⟩
    simp only [Set.mem_ofPred_eq, mul_a, mul_b, mul_c, mul_d, invdet_mul]
    exact ⟨add_mem (mul_mem a e) (mul_mem b g), add_mem (mul_mem a f) (mul_mem b h),
      add_mem (mul_mem c e) (mul_mem d g), add_mem (mul_mem c f) (mul_mem d h),
      mul_mem i j⟩
  inv_mem' := by
    rintro x ⟨a,b,c,d,i⟩
    simp only [Set.mem_ofPred_eq, inv_a, inv_b, inv_c, inv_d, invdet_inv,
      ← invdet_eq, val_det]
    exact ⟨mul_mem i d, mul_mem i (neg_mem b), mul_mem i (neg_mem c), mul_mem i a,
      sub_mem (mul_mem a d) (mul_mem b c)⟩

lemma mem_integral {s : Subring R} {x : GL2 R} :
    x ∈ integral s ↔ x.a ∈ s ∧ x.b ∈ s ∧ x.c ∈ s ∧ x.d ∈ s ∧ invdet x ∈ s := Iff.rfl

lemma det_mem {s : Subring R} {x : GL2 R} (h : x ∈ integral s) : (det x : R) ∈ s :=
  invdet_inv x ▸ (mem_integral.mp ((integral s).inv_mem h)).2.2.2.2

@[simp] lemma upper_mem_integral {s : Subring R} {x : R} : upper x ∈ integral s ↔ x ∈ s := by
  simp [mem_integral, invdet]
@[simp] lemma lower_mem_integral {s : Subring R} {x : R} : lower x ∈ integral s ↔ x ∈ s := by
  simp [mem_integral, invdet]
@[simp] lemma turn_mem_integral (s : Subring R) : turn ∈ integral s := by
  simp [mem_integral, invdet]

lemma integral_box (s : Subring R) :
    (integral s : Set (GL2 R)) =
      coords ⁻¹' ((s : Set R) ×ˢ (s : Set R) ×ˢ (s : Set R) ×ˢ (s : Set R) ×ˢ (s : Set R)) := rfl

lemma compact_integral [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {s : Subring R} (h : IsCompact (s : Set R)) : IsCompact (integral s : Set (GL2 R)) := by
  rw [integral_box]
  exact closedEmbedding_coords.isCompact_preimage (h.prod (h.prod (h.prod (h.prod h))))

lemma open_integral [TopologicalSpace R] [IsTopologicalRing R]
    {s : Subring R} (h : IsOpen (s : Set R)) : IsOpen (integral s : Set (GL2 R)) := by
  rw [integral_box]
  exact (h.prod (h.prod (h.prod (h.prod h)))).preimage continuous_coords

/-! ### Inserting at one component -/

variable {S : Type*} [CommRing S]
variable (f : R →ₙ+* S) (p : R →* S) (law : ∀ x, p x = f x + 1 - f 1)

include law

lemma slot_det (a b c d : R) :
    p (a * d - b * c) = p a * p d - f b * f c := by
  rw [← map_mul, law, law, map_sub, map_mul f b]
  ring

private lemma slot_off (x y : R) : p x * f y = f (x*y) := by
  rw [law, sub_mul, add_mul, ← map_mul, one_mul, ← map_mul, one_mul, add_sub_cancel_right]

def slot : GL2 R →* GL2 S where
  toFun x := ⟨p x.a, f x.b, f x.c, p x.d, by rw [← slot_det f p law]; exact x.unit.map p⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d]
    · rw [← map_mul, law, law, ← map_mul, map_add]; ring
    · rw [mul_comm (f x.b), slot_off f p law, slot_off f p law, map_add, mul_comm x.b]
    · rw [mul_comm (f x.c), slot_off f p law, slot_off f p law, map_add, mul_comm x.c]
    · rw [← map_mul, ← map_mul, law, law, map_add]; ring

variable (x : GL2 R)

lemma det_slot : det (slot f p law x) = Units.map p (det x) :=
  Units.ext (slot_det f p law ..).symm

lemma continuous_slot [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S]
    (hf : Continuous f) (hp : Continuous p) : Continuous (slot f p law) :=
  continuous_hom _ (hp.comp continuous_a) (hf.comp continuous_b) (hf.comp continuous_c)
    (hp.comp continuous_d)

end OAI.NumberTheory.RankCircuits.LT.GL
