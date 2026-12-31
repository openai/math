module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Splitting reserve units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CatWords


variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {A B D : Badges} (h : CatWords A B D)
  (P : Reserve) (q : Gears) (s : Schedule c)
  (x : Badge → Chip) (m : Badge → Micro)

include h

lemma slotLeft (d : Disjoint A.slots B.slots) {i} (hi : i ∈ A.slots) :
    D.atSlot i = A.atSlot i := by
  ext b
  rw [Badges.mem_atSlot, Badges.mem_atSlot]
  refine ⟨?_, fun hb => ⟨h.left hb.1, hb.2⟩⟩
  rintro ⟨hb, rfl⟩
  refine ⟨(Finset.mem_union.mp (h.eq.ge hb)).resolve_right ?_, rfl⟩
  exact fun hb => Finset.disjoint_left.mp d hi (Finset.mem_image_of_mem _ hb)

lemma reserve_mass :
    P.mass D m = P.mass A m * P.mass B m := by
  rw [← h.eq]; exact Finset.prod_union h.disj

lemma slot_unit (d : Disjoint A.slots B.slots) :
    D.unit q s x m = A.unit q s x m * B.unit q s x m := by
  have e : D.slots = A.slots ∪ B.slots := by
    rw [← h.eq]; exact Finset.image_union ..
  unfold Badges.unit
  rw [e, Finset.prod_union d]
  congr 1
  · exact Finset.prod_congr rfl fun _ hi => by rw [h.slotLeft d hi]
  · exact Finset.prod_congr rfl fun _ hi => by rw [h.symm.slotLeft d.symm hi]

lemma reserve_unit (d : Disjoint A.slots B.slots) :
    P.unit D q s x m = P.unit A q s x m * P.unit B q s x m := by
  have e : D.mass m = A.mass m * B.mass m := by
    rw [← h.eq]; exact Finset.prod_union h.disj
  rw [Reserve.unit, Reserve.unit, Reserve.unit, h.slot_unit q s x m d,
    h.reserve_mass, e, ← div_mul_div_comm, mul_mul_mul_comm]

omit [Fintype Leg] in
lemma weight_mul :
    s.weight D = s.weight A * s.weight B := by
  rw [← h.eq, Schedule.weight, Finset.sum_union h.disj, neg_add, Real.exp_add]
  rfl

lemma slot_sigma (d : Disjoint A.slots B.slots) :
    s.sigma D = s.sigma A * s.sigma B := by
  have e : D.slots = A.slots ∪ B.slots := by
    rw [← h.eq]; exact Finset.image_union ..
  unfold Schedule.sigma Schedule.vol
  rw [e, Finset.prod_union d, h.weight_mul, div_mul_div_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.CatWords
