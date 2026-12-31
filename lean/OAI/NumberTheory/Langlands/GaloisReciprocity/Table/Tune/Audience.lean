module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Apex
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Cloud
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Direct

/-!
# The label
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

lemma peak_exists : ∃ p : Apex a.scene, p.full = a.V :=
  Apex.of_full a.flatV a.weighsV.modest a.neV

def hall := a.peak_exists.choose

lemma full_eq : a.hall.full = a.V := a.peak_exists.choose_spec

lemma full_floor : a.hall.full ≤ a.floor := a.full_eq.le.trans a.V_floor

lemma rank_hall : rk (⊤ : a.hall.F) = 1 := by
  change Zoom.mass a.hall.full = _
  rw [a.full_eq, a.massV]

lemma rank_hall_s : rk (⊤ : a.hall.S) = 1 := by
  rw [← a.hall.lift.rank, map_top,a.rank_hall]

def chunk (v : Q.Row) : a.hall.F := ⟨a.part v ⊓ a.hall.full, show _ ≤ a.hall.full from inf_le_right⟩

lemma chunk_bed (v) : (a.chunk v).val ≤ a.bed v :=
  inf_le_left.trans (a.part_bed v)

lemma part_strong (v) : ∃ x, a.scene.sf x = a.part v := by
  choose y e using fun i => a.pass_strong i v
  exact ⟨a.zoom.see y, congrArg a.see (funext e)⟩

lemma chunk_strong (v) : ∃ x, a.hall.lift x = a.chunk v := by
  obtain ⟨x,e⟩ := a.part_strong v
  refine a.hall.strong_lift ⟨x ⊓ a.hall.strong,?_⟩
  rw [map_inf,e,a.hall.lift_strong]
  rfl

def seat (v) := (a.chunk_strong v).choose

lemma lift_seat (v) : a.hall.lift (a.seat v) = a.chunk v :=
  (a.chunk_strong v).choose_spec

variable [Nontrivial R]

lemma direct_chunk : Direct a.chunk := by
  intro v
  rw [disjoint_iff]
  apply Subtype.ext
  let g := groupCell a.chunk ({v} : Set Q.Row)ᶜ
  have h : g.val ≤ a.neg false v := by
    rw [show g = pile _ from rfl,pile_val]
    exact pile_le.mpr fun w => (a.chunk_bed _).trans (a.bed_neg _ w.property)
  apply le_bot_iff.mp
  apply a.overlap_disj a.hall.horiz a.full_floor false v
  · exact (a.chunk v ⊓ g).property
  · exact inf_le_inf ((a.chunk_bed v).trans (a.bed_pos ..)) h

lemma direct_seat : Direct a.seat := by
  intro v
  rw [disjoint_iff]
  apply a.hall.lift.inj
  rw [map_inf,a.lift_seat,map_bot]
  unfold groupCell
  have e := map_pile a.hall.lift.toBoundedLatticeHom
    (fun w : (({v} : Set Q.Row)ᶜ : Set Q.Row) => a.seat w)
  simp only [Beam.toBounded_apply,a.lift_seat] at e
  rw [e]
  exact (a.direct_chunk v).eq_bot

lemma seat_cover : pile a.seat = ⊤ := by
  apply a.direct_seat.cover rk_bot
  rw [a.rank_hall_s]
  apply a.parts_cover.trans_eq
  refine congrArg finsum (funext fun v => ?_)
  rw [← a.hall.lift.rank,a.lift_seat,← a.full_eq]
  rfl

/-- Main label, strong. -/
def audience := a.direct_seat.label a.seat_cover

/-- As viewed in the full lattice. -/
def crowd := a.audience.push a.hall.lift.toBoundedLatticeHom

lemma crowd_atom (v) : a.crowd.atom v = a.chunk v := by
  rw [crowd,Label.push_atom,audience,Direct.label_atom]
  exact a.lift_seat v

lemma crowd_note (v p) : (a.crowd.atom v).val ≤ a.note p v := by
  rw [a.crowd_atom]
  exact inf_le_left.trans (a.part_note v p)

lemma crowd_bed (v) : (a.crowd.atom v).val ≤ a.bed v := by
  rw [a.crowd_atom]; exact a.chunk_bed v

lemma crowd_pos (b v) : (a.crowd.atom v).val ≤ a.pos b v :=
  (a.crowd_bed v).trans (a.bed_pos ..)

lemma crowd_neg (b v) : (a.crowd.cell ({v} : Set Q.Row)ᶜ).val ≤ a.neg b v :=
  (a.crowd.cell_val_le).mpr fun _ ne => (a.crowd_bed _).trans (a.bed_neg _ ne)

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
