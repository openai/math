module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Drum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Reel.ReelPair
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Stroke
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AFBasic

/-! # Delivery to the pigment bench -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open CategoryTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] {i : TFun C E} {a b : q.D} {X Y : C}
variable [Abel C] [Abel E] {p : q.Ink} {s : q.Pigment i} (v : Stroke p s)
  {ρ : ℝ}

open Simulation Filter Topology Reel

variable [TensorExact C] (f : Mor a b)

namespace Stroke
variable [TensorExact E]
variable {f}
  (h : p.Rolling) (k : s.Rolling)
  {j : Mor (i (Can p.L f)) (Can s.L f)}
  (sq : i.map (p.L.map f).range.proj ≫ₐ j = v.give b ≫ₐ (s.L.map f).range.proj)
include sq

private theorem caps (X : C) :
    v.give (b ⊗ₒ q.J X) ≫ₐ k.reel.cap f X =
      i.map (h.reel.cap f X) ≫ₐ (i.mul ..).inv ≫ₐ j ▷ₐ i X := by
  unfold cap
  change _ ≫ₐ (k.turn _ _).hom ≫ₐ _ = i.map ((h.turn _ _).hom ≫ₐ _ ▷ₐ X) ≫ₐ _
  erw [raₐ% v.commute h k,i.map_seq,Mor.seq_assoc,
    raₐ% i.mul_inv_nat, i.map_aid,
    ← wr_seq,← wr_seq,sq]
  rfl

theorem goods (hi : i.RightExact) (x : Cast q.JT X) :
    delivered (h.reel.bench f) (k.reel.bench f) j x =
      (v.give (b ⊗ₒ x.A) ≫ₐ k.reel.send f x).range := by
  change ((i.mul ..).inv ≫ₐ j ▷ₐ _).push (i.toAF.sub (h.reel.send f x).range) = _
  erw [hi.sub_range, ← Mor.range_seq,send,i.map_seq,Mor.seq_assoc, ← v.caps h k sq,
    raₐ% v.natural]
  rfl

end Stroke

open Arith

variable [Measured C] [Measured E] [TensorMeasured E]

theorem Supply.delivered (d : Supply s ρ) (hi : i.RightExact)
    {M : R.C} [IsTorsion M] {r : Mor (q.U b) M}
    (hx : ExactA (q.U.map f) r) (he : r.Epic) :
    Delivered (d.rolling.reel.bench f) := by
  choose j sq using fun n => (d.stroke n).expel hi f _ (Mor.seq_range_proj _)
  refine ⟨fun n => (d.well.rolling n).reel.bench f,j,ρ * R.deg M + 1,?_,?_⟩
  · exact (d.well.bill f hx he).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ one_pos))
  · intro X x
    simp_rw [(d.stroke _).goods (sq := sq _) (hi := hi)]
    exact ⟨.of_forall fun _ => Mor.range_seq_le ..,
      d.tendsto_post (d.rolling.reel.send f x)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
