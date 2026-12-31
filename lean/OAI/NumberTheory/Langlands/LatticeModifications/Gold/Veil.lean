module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Splash
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Capture

/-! # Lowering the veil: transporting image tests on a chest -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT LongBridge
open scoped Ac
variable {I : Type} [Serre.Available.{0}] {B : Machine I} {p : Lamps B}
  {U : UFrame I} {d : WheelDial U p} {A : Type} [GeneralizedBooleanAlgebra A]
  {a : Batch B.N} {x y : Chest A d a} {Ω : A} {j : ℚ}

def veil (w : x.Receipt Ω j) (G : Sb (x.delta Ω j)) : Sb (x.targetD Ω j) :=
  d.box (w.beam.hom.pull ((lamp U p).sub G))

variable (w : x.Receipt Ω j) (G : Sb (x.delta Ω j))

private lemma veil_iff {S : Sb (x.targetD Ω j)} {T}
    (e : w.beam.hom.push (d.ι.sub S) = (lamp U p).sub T) :
    S ≤ veil w G ↔ T ≤ G := by
  rw [← (light_sat U (bulbs p)).faithful.sub_le_sub, ← e, Mor.gc]
  exact forall_congr' fun _ ↦ imp_congr (d.mem_sub ..).symm Iff.rfl

lemma veil_top : veil w G = ⊤ ↔ G = ⊤ := by
  rw [← top_le_iff, ← top_le_iff]
  apply veil_iff
  rw [AF.sub_top,AF.sub_top,Mor.push_top,w.beam.hom_epic.range]

lemma veil_leg (c) :
    (x.legD Ω j c).range ≤ veil w G ↔ (x.beta Ω j c).range ≤ G := by
  apply veil_iff
  rw [d.exact.sub_range, ← Mor.range_seq,w.square c,w.iso.hom_epic.range_seq,
    (light_sat U (bulbs p)).exact.sub_range]

lemma veil_captured (lx : x.Live) (ly : y.Live)
    {f : Tape B a a} (i : wireMap U p f = aid _) (e : y.Earns x f) (c) :
    Duty.splash (M := x.prism.M) (x.legD Ω j c) (y.captured x) ≤ veil w G ↔
      (y.map x f ≫ₐ x.beta Ω j c).range ≤ G := by
  apply veil_iff
  erw [Duty.splash,d.exact.sub_push,Chest.captured_image ly lx i e w.toSeal,
    ← Mor.range_seq,← Mor.range_seq,Mor.seq_assoc,w.square c,Mor.seq_assoc,
    ← Mor.seq_assoc w.iso.inv,w.iso.inv_hom,
    (light_sat U (bulbs p)).exact.sub_range,AF.map_seq]
  simp

omit [GeneralizedBooleanAlgebra A] in
lemma capture_self (l : y.Live) : y.captured y = y.prism.M := by
  rw [Chest.captured, ← l.stable.high,Cabin.top,l.stable.iso.monic.pull_push]
  exact l.flat.lat_get l.le

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
