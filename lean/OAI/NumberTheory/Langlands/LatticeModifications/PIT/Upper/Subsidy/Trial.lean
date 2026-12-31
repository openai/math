module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneCoin

/-! # Cheap turns (compare `Partners`) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

namespace Subsidy

variable {cheap : Addr I → Prop} (h : Subsidy e cheap)
include h

/-- Word in a packet slot at the same label. -/
lemma fresh (p : e.Packet) {A : Addr I} (a : Own e A) :
    ∃ y : Word e, Away e.st y.text A ∧ e.head.lab y.tag = e.head.lab p.val.tag ∧ cheap y.text := by
  obtain ⟨x,r,b,w,v,l⟩ := h.samples A _ p.val.tag.yaw a (parcel p).approaches.supports
  exact ⟨⟨x.caster,r.caster⟩, x.caster_apart b,
    congrArg₂ e.head.label w v, l⟩

lemma turns {o} (k : Keystone e o) (s : Word e) (p : e.Packet)
    (l : e.head.lab s.tag = e.head.lab p.val.tag) :
    ∃ x : Word e, cheap x.text ∧ Away e.st x.text s.text ∧ Away e.st x.text (addr p) ∧
      (∃ g : Pulse M (together x.text s.text), e.Switch (x.tag+s.tag) g) ∧
      e.SwitchArray (x.tag+p.val.tag) x.text p.val.box ∧ e.Even True (x.tag+s.tag) := by
  have su := s.ok.approaches.supports
  obtain ⟨x,a,b,g,v,lx⟩ := h.samples (together s.text (addr p)) _ (-s.tag.yaw)
    (s.ok.usage.union (own p)) su.neg
  have xl := b.mono (.of_forall fun _ => Finset.subset_union_left)
  have xr := b.mono (.of_forall fun _ => Finset.subset_union_right)
  have m : (x.caster.tag+s.tag).WhiteBlank := ⟨by rw [Entry.width_add, g, neg_add_cancel],
    by rw [Entry.yaw_add, v, neg_add_cancel]⟩
  obtain ⟨d,u⟩ := k.inj _ _ _ _ su (parcel p).approaches.supports l
  have n : (x.caster.tag+p.val.tag).WhiteBlank :=
    ⟨by rw [Entry.width_add, ← d]; exact m.1,
      by rw [Entry.yaw_add, ← u]; exact m.2⟩
  have press := k.coiner (fun _ => ⊥) (.of_forall fun _ => Store.tiny_bot _) x.stamp.mark
  obtain ⟨_,sw,_⟩ := (press _ m).switch a s.ok xl
  refine ⟨⟨x.caster,a.caster⟩,lx,x.caster_apart xl,x.caster_apart xr,⟨_,sw⟩,
    (press _ n).switchArray a p.ok xr,fun _ => ?_⟩
  change e.head.label (x.caster.tag+s.tag).width (x.caster.tag+s.tag).yaw = 0
  rw [m.1,m.2]
  have zero := k.basic.heading.label_add 0 0 0 0
  simp only [zero_add] at zero
  exact add_left_cancel (zero.symm.trans (add_zero _).symm)

end Subsidy

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
