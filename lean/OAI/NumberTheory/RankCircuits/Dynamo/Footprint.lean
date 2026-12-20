module
public import OAI.NumberTheory.RankCircuits.Dynamo.Wiring

/-!
Finite footprint (live vertices and inlet).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Spec

open scoped Classical

def keys : ℕ → Finset (List Bool)
  | 0 => {[]}
  | D+1 => insert [] ((keys D).image (false :: ·) ∪ (keys D).image (true :: ·))

def footprint (B D : ℕ) : Finset Site :=
  (keys D ×ˢ (Finset.range (B+1))).image fun (a,j) => ⟨a,j⟩

theorem keys_mem {a : List Bool} {D} (l : a.length ≤ D) : a ∈ keys D := by
  induction a generalizing D with
  | nil => cases D <;> simp [keys]
  | cons b a ih =>
    cases D with
    | zero => simp at l
    | succ D =>
      have := ih (D:=D) (by simpa using l)
      cases b <;> simp [keys,this]

theorem keys_card (D) : (keys D).card + 1 ≤ 2^(D+1) := by
  induction D with
  | zero => simp [keys]
  | succ D ih =>
    rw [keys,pow_succ]
    refine le_trans (Nat.add_le_add_right (Finset.card_insert_le ..) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
      1) 1) ?_
    omega

theorem footprint_card (B D) : (footprint B D).card ≤ 2^(D+1)*(B+1) := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (keys_card D))


theorem footprint_mem {B D} {v : Site} (l : v.key.length ≤ D) (j : v.j ≤ B) :
    v ∈ footprint B D :=
  Finset.mem_image.mpr ⟨(v.key,v.j),
    Finset.mem_product.mpr ⟨keys_mem l, Finset.mem_range.mpr (Nat.lt_succ_of_le j)⟩, rfl⟩

theorem inlet_mem (B D) : Term.inlet ∈ footprint B D :=
  footprint_mem (Nat.zero_le _) (Nat.zero_le _)

theorem Term.OK.mem {B D w C} {e : Term} (h : e.OK B w D C) {v} (t : e.On v) :
    v ∈ footprint B D :=
  footprint_mem (h.depth t.1) (t.2.2.le.trans (h.gate t.1).cap)

end OAI.NumberTheory.RankCircuits.Dynamo.Spec
