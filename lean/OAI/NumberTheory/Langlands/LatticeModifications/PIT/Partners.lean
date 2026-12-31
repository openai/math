module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Emboss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Keystone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Partner criterion for switches

Cost-free switches when the coin press can emboss. With heading
injective, enough to emboss columns of limiting width zero and yaw zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

namespace TestCase

variable {s : Station I} {r : Roles I} {x : TestCase M D}

theorem Ready.inked {p : Sheet M.N D}
    (a : x.Ready s r) (h : Parcel M s r p) (k : x.ctx.Use s p.box.use)
    {Y : I → Tokens} (g : ∀ᶠ i in s.U.f, ∃ j, Y i = x.caster.text i ∪ word ((p.box i).term j)) :
    (Term.mk Y (x.caster.tag+p.tag)).OK s r ∧ Inked s x.stamp.mark Y := by
  let z := x.caster.sheet M * p
  have sel : ∀ᶠ i in s.U.f, ∃ j, Y i = word ((z.box i).term j) := by
    have pa := a.caster.packParcel (M := M)
    have fr : PIT.Fresh s.U (x.caster.sheet M).box p.box := by
      unfold PIT.Fresh
      rw [Term.sheet_use]; exact caster_apart k
    filter_upwards [g,pa.clean.cat h.clean fr] with i gi eq
    obtain ⟨j,ej⟩ := gi
    have ex : word (((x.caster.sheet M).box i).term ()) = x.caster.text i := word_of rfl
    rw [← ex] at ej
    exact ⟨((),j),ej.trans (eq () j).2.2.symm⟩
  have v : Parcel M s r z := a.parcel h k
  refine ⟨⟨⟨v.approaches, ?_⟩, v.usage.mono ?_⟩, ?_⟩
  · change ∀ᶠ i in s.U.f, (Y i).width = _
    filter_upwards [sel,v.term] with i g k
    obtain ⟨j,eq⟩ := g
    rw [eq]; exact (k j).2
  · change ∀ᶠ i in s.U.f, Y i ⊆ _
    filter_upwards [sel] with i g
    obtain ⟨j,eq⟩ := g
    rw [eq]; exact z.box.subset_use i j
  · filter_upwards [sel,a.badge h k] with i g b
    obtain ⟨j,eq⟩ := g
    rw [eq]
    exact ⟨b.1 j,b.2⟩

theorem Ready.inked_term {t : Term I D} (a : x.Ready s r) (h : t.OK s r)
    (k : x.ctx.Use s t.text) :
    (Term.mk (together x.caster.text t.text) (x.caster.tag+t.tag)).OK s r ∧
      Inked s x.stamp.mark (together x.caster.text t.text) := by
  refine a.inked h.packParcel (by rw [Term.sheet_use]; exact k) ?_
  exact .of_forall fun _ => ⟨(),congrArg (_ ∪ ·) (word_of rfl).symm⟩

end TestCase

namespace Edict

variable {e : Edict M D ι} {x : TestCase M D} {r : Region M}

theorem Emboss.switch {t : Term I D}
    (h : e.Emboss x.stamp.mark r (x.caster.tag+t.tag))
    (a : x.Ready e.st e.roles) (v : e.TermOK t) (k : x.ctx.Use e.st t.text) :
    ∃ g : Pulse M (together x.caster.text t.text),
      e.Switch (x.caster.tag+t.tag) g ∧ (Pulse.shot g).Uses e.st.U (fun i => (r i)ᶜ) := by
  obtain ⟨u,m⟩ := a.inked_term v k
  obtain ⟨f,h⟩ := h
  exact ⟨fun i => f i _,h _ u m _ (.of_forall fun _ => rfl)⟩

theorem Emboss.switchArray {p : Sheet M.N D}
    (h : e.Emboss x.stamp.mark r (x.caster.tag+p.tag))
    (a : x.Ready e.st e.roles) (v : e.loom.OK p) (k : x.ctx.Use e.st p.box.use) :
    e.SwitchArray (x.caster.tag+p.tag) x.caster.text p.box := by
  obtain ⟨f,h⟩ := h
  refine ⟨fun i _ => f i _, fun Y g s => ?_⟩
  obtain ⟨u,m⟩ := a.inked v.toParcel k (Y := Y) (by
    filter_upwards [s] with i si
    obtain ⟨j,e,_⟩ := si
    exact ⟨j,e.symm⟩)
  refine (h _ u m _ ?_).1
  filter_upwards [s] with i si
  obtain ⟨j,e,eq⟩ := si
  rw [← eq]
  exact Eq.rec (motive := fun Y h => (h ▸ f i _ : M.Mask i → EntryCoin M i Y) = f i Y) rfl e

variable {flat : Prop}

theorem Partners.turns (h : e.Partners flat) : e.Turns flat := by
  intro t p v k _ eq
  obtain ⟨x,a,b,g,w,z⟩ := h _ (v.usage.union k.usage) (fun _ => ⊥)
    (.of_forall fun _ => Store.tiny_bot _) _ _ v.approaches k.approaches eq
  have l := b.mono (.of_forall fun _ => Finset.subset_union_left)
  have r := b.mono (.of_forall fun _ => Finset.subset_union_right)
  obtain ⟨_,d,_⟩ := w.switch a v l
  exact ⟨x.caster,a.caster,x.caster_apart l,x.caster_apart r,
    ⟨_,d⟩, z.switchArray a k r,g⟩

theorem Partners.kickback (h : e.Partners flat)
    {t A} (v : e.TermOK t) (k : Usage e.st.U e.st.K e.st.F e.roles A)
    (u : ThinZone e.st.U r) :
    e.Kickback flat t A r := by
  obtain ⟨x,a,b,g,w,_⟩ := h _ (v.usage.union k) r u _ _ v.approaches v.approaches rfl
  have l := b.mono (.of_forall fun _ => Finset.subset_union_left)
  have r := b.mono (.of_forall fun _ => Finset.subset_union_right)
  exact ⟨x.caster,a.caster,x.caster_apart l,x.caster_apart r,g,w.switch a v l⟩

theorem Coiner.partners (h : e.Coiner) (b : e.Basic)
    (k : e.head.Injective e.st.F) (flat : Prop) : e.Partners flat := by
  intro A ha r hr t u v w eq
  obtain ⟨a,ra⟩ := b.stair ha
  let z := stillEntry (I := I) (-t.width) (-t.yaw)
  have c : a.Cash e.st z := ra.cash_still v.supports.neg _
  have m : (z+t).WhiteBlank := ⟨neg_add_cancel _,neg_add_cancel _⟩
  obtain ⟨d,g⟩ := k _ _ _ _ v.supports w.supports eq
  have n : (z+u).WhiteBlank :=
    ⟨by rw [Entry.width_add, ← d]; exact m.1,
      by rw [Entry.yaw_add, ← g]; exact m.2⟩
  refine ⟨a.sample z,ra.trial z c,ra.start z c,?_,h r hr _ _ m,h r hr _ _ n⟩
  intro _
  change e.head.label (z+t).width (z+t).yaw = 0
  rw [m.1,m.2]
  have d := b.heading.label_add 0 0 0 0
  simp only [zero_add] at d
  exact add_left_cancel (d.symm.trans (add_zero _).symm)

end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
