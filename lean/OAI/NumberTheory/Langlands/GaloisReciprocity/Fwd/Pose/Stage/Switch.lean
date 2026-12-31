module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Coordinates

/-! Meter wire permutations and commutation of readings. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

open Tip

namespace Switch

section

variable {C : Ac} [Tensor C] (X : C)

def lastTwo := (IsoA.refl X).tensor (tBraid X X)

def firstTwo :=
  (tBraid X (X ⊗ₒ X)).trans (Tip.last.iso X)

theorem last_two :
    (lastTwo X).hom ≫ₐ (lastTwo X).hom = aid _ := by
  change (X ◁ₐ (tBraid X X).hom) ≫ₐ X ◁ₐ (tBraid X X).hom = _
  rw [← tMap_seq,tSymmetry,Mor.aid_seq,tMap_aid]

theorem first_assoc :
    (tAssoc X X X).hom ≫ₐ (firstTwo X).hom =
      (tBraid X X).hom ▷ₐ X ≫ₐ (tAssoc X X X).hom := by
  change _ ≫ₐ (tBraid X _).hom ≫ₐ (tAssoc X X X).hom ≫ₐ (lastTwo X).hom = _
  rw [← Mor.seq_assoc (tBraid ..).hom, ← Mor.seq_assoc, tHexagon, Mor.seq_assoc, Mor.seq_assoc]
  rw [show X ◁ₐ (tBraid X X).hom = (lastTwo X).hom from rfl, last_two, Mor.seq_aid]

theorem first_two [Abel C] :
    (firstTwo X).hom ≫ₐ (firstTwo X).hom = aid _ := by
  apply (tAssoc X X X).hom_epic.cancel.mp
  rw [← Mor.seq_assoc,first_assoc,Mor.seq_assoc,first_assoc, ← Mor.seq_assoc,
    ← tMap_seq, tSymmetry, Mor.aid_seq, tMap_aid, Mor.aid_seq, Mor.seq_aid]

end

end Switch

abbrev swap : RankHom d.duo.Cut d.duo.Cut :=
  (tBraid d.seed.gen d.seed.gen).rankHom
abbrev swap12 : RankHom d.trio.Cut d.trio.Cut :=
  (Switch.firstTwo d.seed.gen).rankHom
abbrev swap23 : RankHom d.trio.Cut d.trio.Cut :=
  (Switch.lastTwo d.seed.gen).rankHom

variable {S : Type*} [MeasurableSpace S]

private theorem push_two {X : d.R.G} (e : IsoA X X)
    (h : e.hom ≫ₐ e.hom = aid _) (x : Meter (Sb X) S) :
    (x.push e.rankHom).push e.rankHom = x := by
  ext1
  change e.hom.push (e.hom.push _) = _
  rw [← Mor.seq_push, h, Mor.aid_push]

theorem swap_twice (x : Meter d.duo.Cut S) :
    (x.push d.swap).push d.swap = x :=
  push_two d _ (tSymmetry ..) x

theorem swap12_twice (x : Meter d.trio.Cut S) :
    (x.push d.swap12).push d.swap12 = x :=
  push_two d _ (Switch.first_two ..) x

theorem swap23_twice (x : Meter d.trio.Cut S) :
    (x.push d.swap23).push d.swap23 = x :=
  push_two d _ (Switch.last_two ..) x

variable (x : Meter d.duo.Cut S)

theorem L₁₂_cell (F : Set S) :
    (x.push d.L₁₂).cell F = (tAssoc _ _ _).hom.push ((x.cell F).tensor ⊤) :=
  (mid.extend_top d.seed _).symm

theorem L₁₃_cell (F : Set S) :
    (x.push d.L₁₃).cell F = (last.iso _).hom.push ((x.cell F).tensor ⊤) :=
  (last.extend_top d.seed _).symm

theorem L₂₃_cell (F : Set S) :
    (x.push d.L₂₃).cell F = (⊤ : d.seed.Cut).tensor (x.cell F) :=
  back_apply ..

theorem swap12_12 : (x.push d.L₁₂).push d.swap12 = (x.push d.swap).push d.L₁₂ := by
  ext1 F _
  rw [d.L₁₂_cell]
  change (Switch.firstTwo _).hom.push ((x.push d.L₁₂).cell F) = _
  rw [d.L₁₂_cell, ← Mor.seq_push, Switch.first_assoc, Mor.seq_push, Sb.push_tensor, Mor.aid_push]
  rfl

theorem swap12_23 : (x.push d.L₂₃).push d.swap12 = x.push d.L₁₃ := by
  ext1 F _
  change ((tBraid ..).hom ≫ₐ (last.iso _).hom).push ((x.push d.L₂₃).cell F) = _
  rw [d.L₂₃_cell, Mor.seq_push, Sb.braid_push_tensor, d.L₁₃_cell]

theorem swap12_13 : (x.push d.L₁₃).push d.swap12 = x.push d.L₂₃ := by
  rw [← d.swap12_23, d.swap12_twice]

theorem swap23_23 : (x.push d.L₂₃).push d.swap23 = (x.push d.swap).push d.L₂₃ := by
  ext1 F _
  rw [d.L₂₃_cell]
  change (_ ◁ₐ (tBraid ..).hom).push ((x.push d.L₂₃).cell F) = _
  rw [d.L₂₃_cell, Sb.push_tensor, Mor.aid_push]
  rfl

theorem swap23_12 : (x.push d.L₁₂).push d.swap23 = x.push d.L₁₃ := by
  ext1 F _
  change (_ ◁ₐ (tBraid ..).hom).push ((x.push d.L₁₂).cell F) = _
  rw [d.L₁₂_cell, d.L₁₃_cell, Tip.iso_last, Mor.seq_push]

theorem swap23_13 : (x.push d.L₁₃).push d.swap23 = x.push d.L₁₂ := by
  rw [← d.swap23_12, d.swap23_twice]

theorem L₁₂_pos : 0 < d.L₁₂.scale := by rw [cyl_scale,d.seed_rank]; exact zero_lt_one

namespace Chart

variable {d} (c : d.Chart) {t s r : ℝ}

theorem transpose (ts : d.Short t s) (m n) :
    d.coord (c.read t s m) n =
      (d.coord ((c.read s t n).push d.swap) m).map conj (by fun_prop) := by
  apply Meter.push_injective d.L₁₂_pos
  dsimp only
  rw [push_coord, Meter.push_map, push_coord]
  apply (c.triple ts ts (d.short s) m n).flip
  have h := (c.triple ts.symm (d.short s) ts n m).push d.swap12
  rwa [d.swap12_12,d.swap12_13,d.swap12_23] at h

/-- Commutation against an entire reading-family transfers to the reverse. -/
theorem commute_of_reverse (ts : d.Short t s)
    {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    (f : RankHom d.duo.Cut α) {p : Meter α S}
    (h : ∀ n, p.Commute (((c.read s t n).push d.swap).push f))
    (m) : p.Commute ((c.read t s m).push f) := by
  apply commute_of_coord
  intro n
  rw [← push_coord, c.transpose ts, Meter.push_map, push_coord]
  unfold coord
  exact ((h n).map_right _ _).map_right _ _

theorem commute_13_23 (ts : d.Short t s) (tr : d.Short t r) (sr : d.Short s r) (m n) :
    ((c.read t r m).push d.L₁₃).Commute ((c.read s r n).push d.L₂₃) :=
  (c.triple ts tr sr m n).commute.symm

theorem commute_12_23 (ts : d.Short t s) (tr : d.Short t r) (sr : d.Short s r) (m n) :
    ((c.read t s m).push d.L₁₂).Commute ((c.read s r n).push d.L₂₃) := by
  apply c.commute_of_reverse sr
  intro i
  rw [← d.swap23_23, ← d.swap23_13]
  exact (c.commute_13_23 tr ts sr.symm m i).push d.swap23

theorem commute_12_13 (ts : d.Short t s) (tr : d.Short t r) (sr : d.Short s r) (m n) :
    ((c.read t s m).push d.L₁₂).Commute ((c.read t r n).push d.L₁₃) := by
  apply Meter.Commute.symm
  apply c.commute_of_reverse ts
  intro i
  rw [← d.swap12_12, ← d.swap12_23]
  exact (c.commute_12_23 ts.symm sr tr i n).symm.push d.swap12

theorem commute (ts : d.Short t s) (m n) : (c.read t s m).Commute (c.read t s n) := by
  rw [← Meter.commute_push_iff d.L₁₂_pos]
  apply commute_of_coord
  intro i
  apply (c.triple ts ts (d.short s) n i).commute_transfer
  · exact c.commute_12_13 ts ts (d.short s) _ _
  · exact c.commute_12_23 ts ts (d.short s) _ _

theorem commute_swap (ts : d.Short t s) (m n) :
    (c.read t s m).Commute ((c.read s t n).push d.swap) := by
  apply Meter.Commute.symm
  apply commute_of_coord
  intro i
  rw [c.transpose ts]
  unfold coord
  exact (((c.commute ts.symm n i).push d.swap).map_right _ _).map_right _ _

theorem commute_tag₂ (ts : d.Short t s) (m) :
    (c.read t s m).Commute ((d.tag s).push d.L₂) :=
  (c.pair ts m).commute

theorem commute_tag₁ (ts : d.Short t s) (m) :
    (c.read t s m).Commute ((d.tag t).push d.L₁) :=
  commute_of_coord fun i => (c.pair ts i).commute_transfer
    (c.commute_tag₂ ts m) (c.commute ts m i)

end Chart

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
