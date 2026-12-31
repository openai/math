module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Mine.MinePrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Filter Mirror
open scoped Ac Topology

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type} {S : Type*} {U : UFrame I} {c : Capsule C sites}
variable {g : I → Gear} {B : ∀ i, (g i).N}


namespace Shipment

variable (m : Shipment g B c) (s : Mine c S) {a : S → ℝ}

lemma room_iff : (m.crate s.store U).Room a ↔ Admits U (depth g) a := by
  unfold Crate.Room Crate.Deep Admits
  apply and_congr Iff.rfl
  apply exists_congr
  intro t
  change ((0 ≤ t ∧ ∀ᶠ i in U.f, 1*t ≤ depth g i) ∧ _) ↔ _
  simp only [one_mul]
  exact and_assoc.trans (and_congr Iff.rfl and_comm)

lemma cost_coin (E : Nugget c (depth g)) (i : I) :
    (m.crate s.store U).cost (m.coin E) i = rk (E i) / c.unit i := by
  change gap ⊤ ((m.label i).sp _) / (1 * ((m.label i).factor * c.unit i)) = _
  rw [Stamp.colength_sp, one_mul, mul_div_mul_left _ _ (m.label i).pos.ne']

lemma sp_bill (i : I) (x : sites i) :
    (m.label i).sp (s.bill (depth g) a i x) = (m.stall s.store i).bill a x := by
  exact ((m.label i).sp_tail ..).trans (by
    unfold Stall.bill Stall.slice
    rw [show (m.stall s.store i).width = 1 from rfl, one_mul]
    rfl)

lemma pays_coin (E : Nugget c (depth g)) :
    (m.crate s.store U).Pays a (m.coin E) ↔ s.Catches U (depth g) a E := by
  unfold Crate.Pays Mine.Catches
  refine forall_congr' fun n => forall_congr' fun ε => forall_congr' fun _ => ?_
  refine eventually_congr (Eventually.of_forall fun i =>
    forall_congr' fun x => imp_congr Iff.rfl ?_)
  change gap ((m.label i).sp _) ((m.stall s.store i).bill _ _) ≤
    ε * (1 * ((m.label i).factor * c.mass i)) ↔ _
  erw [← sp_bill, Stamp.gap_sp, one_mul, mul_left_comm ε,
    mul_le_mul_iff_right₀ (m.label i).pos]

lemma coin_sup (l : ∀ i, Finset (sites i)) :
    m.coin (fun i => (l i).sup (s.bill (depth g) a i)) =
      Crate.Sparse.meet (m.crate s.store U) l a := by
  classical
  funext i
  change (m.label i).sp ((l i).sup _) = (l i).inf ((m.stall s.store i).bill a)
  induction l i using Finset.induction_on with
  | empty =>
      erw [Finset.sup_empty, Finset.inf_empty]
      exact (m.label i).sp_bot
  | @insert x t _ ih =>
      erw [Finset.sup_insert, Stamp.sp_sup, sp_bill, ih, Finset.inf_insert]

lemma price_mine (h : (m.crate s.store U).Healthy)
    (adm : Admits U (depth g) a) : s.Price U (depth g) a ((m.crate s.store U).value a) := by
  have rm := (m.room_iff s).mpr adm
  constructor
  · obtain ⟨l,hf⟩ := h.exists_meet rm
    erw [← coin_sup] at hf
    exact ⟨_, (m.pays_coin s _).mp hf.pays, (hf.limit h rm).congr (m.cost_coin s _)⟩
  · intro ε he
    obtain ⟨l,⟨n,B,v⟩,b⟩ := h.reaches_value rm ε he
    erw [← coin_sup] at b
    refine ⟨n,max 0 B,le_max_left .., ?_⟩
    filter_upwards [v,b] with i hi bi
    rw [m.cost_coin s,le_div_iff₀ (c.unit_pos _)] at bi
    exact ⟨l i,hi.1,le_trans (by
      have p := hi.2
      change _ * ((m.label i).factor * c.mass i) ≤ B * ((m.label i).factor * c.unit i) at p
      rw [mul_left_comm _ (m.label i).factor, mul_left_comm B,
        mul_le_mul_iff_right₀ (m.label i).pos] at p
      exact p) (mul_le_mul_of_nonneg_right (le_max_right _ B) (c.unit_pos _).le),bi⟩

lemma full_coin_iff (h : (m.crate s.store U).Healthy)
    (adm : Admits U (depth g) a) (E : Nugget c (depth g)) :
    (m.crate s.store U).Full a (m.coin E) ↔
    s.Catches U (depth g) a E ∧
      Tendsto (fun i => rk (E i) / c.unit i) U.f (𝓝 ((m.crate s.store U).value a)) := by
  have rm := (m.room_iff s).mpr adm
  constructor
  · intro hf
    exact ⟨(m.pays_coin s _).mp hf.pays, (hf.limit h rm).congr (m.cost_coin s _)⟩
  · rintro ⟨ca,t⟩
    apply h.full rm ((m.pays_coin s _).mpr ca)
    intro ε he
    filter_upwards [t.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with i hi
    rw [m.cost_coin]
    exact hi.le

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
