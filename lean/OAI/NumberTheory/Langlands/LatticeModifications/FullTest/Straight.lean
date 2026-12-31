module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseWidths
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh

/-!
# Straightening annual widths by adding one fresh word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter

variable {I : Type} {M : Machine I}

variable {s : Station I} {m : I → Marker} {p q : Sheet M.N Idle}

/-! ### Passive isomorphism transport -/

section
variable {a b : Batch M.N} (d : Rib a b)

include d

lemma weight_rib : weight M a = weight M b := by
  funext i
  unfold weight
  refine Fintype.sum_equiv (d.val i).reindex _ _ (fun j => ?_)
  exact (M.bench i).rank_eq ((M.bench i).F.iso ((d.val i).iso j))

lemma use_sub (i) : a.use i ⊆ b.use i := by
  refine a.use_subset _ (fun j => ?_)
  rw [word,(d.val i).degree j]
  exact b.subset_use ..

end

private lemma badge {a b : Batch M.N} (d : Rib a b)
    (h : PIT.Badge s b m) : PIT.Badge s a m := by
  filter_upwards [h] with i w
  refine ⟨fun j => ?_,w.2⟩
  rw [word,(d.val i).degree j]
  exact w.1 _

lemma Glint.rib (h : Glint s m q) (d : Rib p.box q.box)
    (e : p.tag = q.tag) : Glint s m p := by
  refine ⟨⟨⟨?_,h.allowed.mono (.of_forall (use_sub d)),?_⟩,
    h.regular.mono (.of_forall (use_sub d)), badge d h.badge,
    by rw [weight_rib d]; exact h.mass⟩, by rw [e]; exact h.white⟩
  · rw [e]; exact h.approaches
  · rw [e]
    filter_upwards [h.term] with i w j
    dsimp only
    rw [word,(d.val i).degree j]
    exact w _

lemma GlintL.rib (h : GlintL s m q) (d : Rib p.box q.box)
    (e : p.tag = q.tag) : GlintL s m p := by
  refine ⟨⟨⟨?_,h.allowed.mono (.of_forall (use_sub d)),?_⟩,
    h.regular.mono (.of_forall (use_sub d)), badge d h.badge,
    by rw [weight_rib d]; exact h.mass⟩, by rw [e]; exact h.white, ?_⟩
  · rw [e]; exact h.approaches
  · rw [e]
    filter_upwards [h.term] with i w j
    dsimp only
    rw [word,(d.val i).degree j]
    exact w _
  · filter_upwards [h.nn] with i w j
    rw [word,(d.val i).degree j]
    exact w _

/-! ### Relatively wide second factor -/

def Gap (p : Sheet M.N Idle) (i : I) : Qty := p.tag.year i - p.tag.width

lemma gap_fee (h : WideL s p) : Fee s (Gap p) := fee_diff h.approaches

lemma WideL.straight (a : WideL s p) (b : Clear s q) (d : Fresh s.U p.box q.box)
    (g : Gap p ≤ᶠ[s.U.f] Gap q) : Wide s (p*q) := by
  have h := a.mul (Wide.ofClear b).relax d
  refine ⟨h.approaches,h.allowed,?_⟩
  filter_upwards [a.term,b.term,a.clean.cat b.clean d,g] with i a b c g
  rw [Sheet.mul_box,Sheet.mul_tag]
  rintro ⟨j,k⟩
  refine ⟨(c j k).1,?_⟩
  rw [(c j k).2.2,Tokens.width_union (c j k).2.1,(b k).2]
  refine ⟨?_,add_le_add (a j).2.2 le_rfl⟩
  rw [Entry.width_add]
  calc
    _ = (p.tag.width + p.tag.width - p.tag.year i) + (Gap p i + q.tag.width) := by
      unfold Gap; abel
    _ ≤ _ := add_le_add (a j).2.1 (le_sub_iff_add_le.mp g)

lemma BroadL.straight {r} (a : BroadL M s r p)
    (b : Parcel M s r q) (d : Fresh s.U p.box q.box)
    (g : Gap p ≤ᶠ[s.U.f] Gap q) :
    Broad M s r (p*q) :=
  let h := a.mul (Broad.ofParcel b).relax d
  ⟨a.toWideL.straight b.toClear d g,h.usage,h.bound⟩

lemma MeterL.straight {r} (a : MeterL s m p) (b : Parcel M s r q)
    (d : Fresh s.U p.box q.box) (g : Gap p ≤ᶠ[s.U.f] Gap q)
    (h : ∀ᶠ i in s.U.f, (m i).word ⊆ (s.K i).tokens →
      (s.K i).Before (q.box.use i) (m i).word) :
    Meter s m (p*q) where
  toWide := a.toWideL.straight b.toClear d g
  regular :=
    (a.regular.union (Broad.ofParcel b).regular).mono (a.clean.use_mul b.clean)
  badge := by
    rw [Sheet.mul_box]
    filter_upwards [a.badge,a.clean.cat b.clean d,h,a.allowed.valid] with i mark cat h u
    refine ⟨?_,mark.2⟩
    rintro ⟨j,k⟩
    rw [(cat j k).2.2]
    refine (mark.1 j).union ((h ?_).mono (q.box.subset_use i k) (Finset.Subset.refl _))
    exact (mark.1 j).subset.trans ((p.box.subset_use i j).trans u)
  mass := by
    obtain ⟨_,w⟩ := a.hasMass
    exact bounded_above (mass_mul w (Broad.ofParcel b))

variable {t : Term I Idle}

/-- A pad: word of limiting width zero and nonnegative actual width. -/
structure Sole (s : Station I) (r : Roles I) (t : Term I Idle) : Prop
    extends t.OK s r where
  free : t.tag.width = 0

lemma Sole.nonneg {r} (a : Sole s r t) :
    ∀ᶠ i in s.U.f, 0 ≤ (t.text i).width := by
  filter_upwards [a.width,a.approaches.le] with i w l
  rw [w,← a.free]; exact l

lemma Sole.left {r} (a : Sole s r t) (p : Sheet M.N Idle) :
    (t.sheet M * p).tag.width = p.tag.width :=
  show t.tag.width + _ = _ by rw [a.free,zero_add]

lemma Sole.right {r} (a : Sole s r t) (p : Sheet M.N Idle) :
    (p * t.sheet M).tag.width = p.tag.width :=
  show _ + t.tag.width = _ by rw [a.free,add_zero]

variable {J : Type*} [Finite J]

theorem straighten (k : WellStocked s.U s.K s.F)
    {p : J → Sheet M.N Idle} (h : ∀ j, GlintL s m (p j)) :
    ∃ t, Sole s (openLane I) t ∧
      ∀ j, Fresh s.U (t.sheet M).box (p j).box ∧ Glint s m (t.sheet M * p j) := by
  obtain ⟨A,a,_,v⟩ := k.inflating.buffered_cover (fun j => (h j).allowed.valid)
      (fun j => (h j).regular.1)
  obtain ⟨_,l⟩ := k.has_opening
  obtain ⟨y,z,w,g⟩ := wallet l.1 s.F.supports_zero (fun j => gap_fee (h j).toWideL)
  obtain ⟨X,u,f⟩ := earliest l ManyRoles.univ a w
  let t : Term I Idle := ⟨X,⟨0,y,0⟩⟩
  have c : Sole s (openLane I) t := ⟨⟨⟨z,f.mono fun _ b => b.2.1⟩,u⟩,rfl⟩
  refine ⟨t,c,fun j => ?_⟩
  have d : Fresh s.U (p j).box (t.sheet M).box := by
    unfold Fresh
    rw [Term.sheet_use]
    filter_upwards [f,v j] with i f v
    exact f.1.mono_left v
  have meter : Meter s m (p j * t.sheet M) := by
    refine (h j).toMeterL.straight c.packParcel d ?_ ?_
    · filter_upwards [g j] with i r
      change _ ≤ y i - 0
      simpa using r
    · rw [Term.sheet_use]
      exact f.mono fun _ b => b.2.2 _
  have glint : Glint s m (p j * t.sheet M) :=
    ⟨meter,by rw [c.right]; exact (h j).white⟩
  exact ⟨d.mono fun _ x => x.symm, glint.rib (Rib.braid _ _) (add_comm ..)⟩

namespace Stock

variable {S : Stock M} {A : I → Tokens}

lemma Depot.jump (d : S.Depot) (a : S.Used A) {x} (sx : S.F.supports x)
    {e : J → I → Qty} (h : ∀ j, Fee S.s (e j)) :
    ∃ t : Term I Idle, t.OK S.s S.w.roles ∧ S.policy t.text ∧
      apartFrom S.s t.text A ∧ t.tag.width = x ∧
      ∀ j, e j ≤ᶠ[S.U.f] Gap (t.sheet M) := by
  obtain ⟨b,r,p⟩ := d A a
  obtain ⟨y,z,w,g⟩ := wallet r.lane.1 sx h
  have c : b.Cash S.s (D := Idle) ⟨x,y,0⟩ := ⟨z,w⟩
  exact ⟨_,(r.trial _ c).caster,p _ c,TestCase.caster_apart (r.start _ c),rfl,
    fun j => (g j).mono fun _ k => le_sub_iff_add_le'.mpr k⟩

lemma okTerm (a : t.OK S.s S.w.roles) (p : S.policy t.text) :
    S.OK (t.sheet M) :=
  ⟨.ofParcel a.packParcel, by rw [Term.sheet_use]; exact p⟩

structure Patten (S : Stock M) (t : Term I Idle) : Prop
    extends Sole S.s S.w.roles t where
  policy : S.policy t.text

lemma Patten.ok (c : S.Patten t) : S.OK (t.sheet M) :=
  okTerm c.toOK c.policy

lemma boundL (p : S.PacketL) : S.OKL p.val := p.ok

lemma holdsL (p : S.PacketL) : S.Holds p.val.box.use :=
  ⟨(boundL p).usage,(boundL p).policy⟩

open Upper (In)

lemma hold_setL (a : S.Ideal) (L : Set S.PacketL) (fin : L.Finite) :
    ∃ A, S.Holds A ∧ ∀ p ∈ L, In S.s p.val.box.use A := by
  induction L, fin using Set.Finite.induction_on with
  | empty => exact ⟨_,⟨Usage.empty, a.empty⟩, fun _ h => h.elim⟩
  | @insert p _ _ _ ih =>
    obtain ⟨A,h,i⟩ := ih
    refine ⟨_, h.join a (holdsL p), ?_⟩
    rintro q (rfl|hq)
    · exact .right ..
    · exact (i q hq).trans (.left ..)

/-- Condition on a packet for which a patten fits. -/
structure Lace (t : Term I Idle) (p : S.PacketL) : Prop where
  fresh : Fresh S.U p.val.box (t.sheet M).box
  ok : S.OK (p.val * t.sheet M)

lemma patten (d : S.Depot) (a : S.Ideal) {L : Set S.PacketL} (fin : L.Finite) :
    ∃ t, S.Patten t ∧ ∀ p ∈ L, Lace t p := by
  obtain ⟨A,u,v⟩ := hold_setL a L fin
  have := fin.to_subtype
  obtain ⟨t,c,π,f,w,g⟩ := d.jump u.used S.F.supports_zero
    (fun p : L => gap_fee (boundL p.val).toWideL)
  refine ⟨t,⟨⟨c,w⟩,π⟩,fun p k => ?_⟩
  have e : Fresh S.U p.val.box (t.sheet M).box := by
    unfold Fresh
    rw [Term.sheet_use]
    filter_upwards [v p k,f] with _ h d using d.symm.mono_left h
  exact ⟨e,(boundL p).toBroadL.straight c.packParcel e (g ⟨p,k⟩),
    a.mono (a.union (boundL p).policy (okTerm c π).policy)
      ((boundL p).clean.use_mul c.packParcel.clean)⟩

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
