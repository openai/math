module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Frame
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! Kite spines: the common marks and their stock. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw

open Supply Filter Haul Sack

variable {I : Type} (s : Station I)

def lot (b : I → Bank) (i : I) := (b i).union

structure Axis (b : I → Bank) : Prop where
  stamp : ∀ᶠ i in s.U.f, (b i).template.slots = s.F.slots ∧ s.Gate (b i).template
  allowed : Allowed s.U s.K s.F (lot b)
  spare : RoleSpare s.U (lot b)
  size : s.F.Nonempty → ∀ r, ∀ᶠ i in s.U.f, r ≤ (b i).n
  empty : ¬s.F.Nonempty → ∀ᶠ i in s.U.f, (b i).n = 1

variable {M : Machine I}

structure Spoke (b : I → Bank) (a : Stamp M) (t : ℝ) : Prop extends
    Axis s b where
  ticket : a.Ticket s t
  lead : s.Before (lot b) a.text

def Ahead (b : I → Bank) (a : Stamp M) (Y) :=
  s.Before Y (lot b) ∧ s.Before Y a.text

variable {s} {a c : Stamp M} {t : ℝ} {b : I → Bank}

theorem Axis.positive (h : Axis s b) : ∀ᶠ i in s.U.f, 1 ≤ (b i).n := by
  by_cases k : s.F.Nonempty
  · exact h.size k 1
  · exact (h.empty k).mono fun _ e => e.ge

theorem slots_blank (k : ¬s.F.Nonempty) : s.F.slots = ∅ := by
  simp [Face.slots,Finset.not_nonempty_iff_eq_empty.mp k]

private theorem pool_lot (m) : (pool m).union = m.bank.union := by
  by_cases h : m.slots = ∅
  · rw [union_blank ((pool_slots _).trans h),union_blank (b := m.bank) h]
  · simp [pool,h]

private theorem axis (h : WellStocked s.U s.K s.F)
    (u : a.Ticket s t) (q : High s a.mark)
    (e : ∀ᶠ i in s.U.f, b i = pool (a.mark i)) : Axis s b where
  stamp := by
    filter_upwards [u.mark,e] with i m p
    rw [p,pool_slots,Station.Gate,pool_addr]
    exact m
  allowed := by
    constructor
    · filter_upwards [u.allowed.valid,q,h.lowMarks,e] with i v l k p
      rw [lot,p,pool_lot]
      exact Marker.bank_stock k l v
    · filter_upwards [u.allowed.fits,e] with i f p
      rw [lot,p,pool_lot]
      exact Bank.fits (Marker.fits_iff.mpr ((Marker.fits_iff (m := a.mark i)).mp f))
  spare := u.spare.via_addr (by
    filter_upwards [e] with i p
    rw [lot,p,pool_lot]
    intro x k
    rw [Bank.addr k]
    obtain ⟨j,g⟩ := Bank.mem_union.mp k
    obtain ⟨_,o,_⟩ := Marker.mem_word.mp g
    exact ⟨_, Marker.token_mem (m := a.mark i) o,rfl⟩)
  size k r := by
    filter_upwards [u.mark,h.inflating r,u.allowed.valid,e] with i m f v p
    have g : (a.mark i).slots.Nonempty := by rw [m.1]; exact k.image _
    rw [p,pool,ite_eq_right g.ne_empty]
    obtain ⟨_,o⟩ := g
    exact f _ (v (Marker.token_mem o))
  empty k := by
    filter_upwards [u.mark,e] with i m p
    rw [p,pool,ite_eq_left (m.1.trans (slots_blank k))]

private theorem lead {K : Kit} {m n : Marker}
    (h : K.key m.addr ≤ K.key n.addr)
    (k : n.low = false ∨ K.key m.addr < K.key n.addr) :
    K.Before (pool m).union n.word := by
  rw [pool_lot]
  intro _ x _ y
  rw [Bank.score_of_mem _ x,Marker.score_of_mem _ y,Marker.bank_score, Marker.score]
  rcases lt_or_eq_of_le h with h|h
  · exact Prod.Lex.left _ _ h
  · rw [h,k.resolve_right (not_lt_of_ge h.ge)]
    exact Prod.Lex.right _ (by decide)

private def key (s : Station I) (a : Stamp M) (i) := (s.K i).key (a.mark i).addr

theorem spokes (h : WellStocked s.U s.K s.F)
    (u : a.Ticket s t) (v : c.Ticket s t) (q : High s a.mark)
    (k : High s c.mark ∨
      (∀ᶠ i in s.U.f, (s.K i).key (a.mark i).addr < (s.K i).key (c.mark i).addr)) :
    Spoke s (reserve s a c) a t ∧ Spoke s (reserve s a c) c t := by
  have w : ∀ᶠ i in s.U.f, (c.mark i).low = false ∨ key s a i < key s c i :=
    Ultrafilter.eventually_or.mpr k
  have d : Axis s (reserve s a c) := by
    have o : ∀ᶠ i in s.U.f, key s a i ≤ key s c i ∨ key s c i < key s a i :=
      .of_forall fun _ => le_or_gt _ _
    rcases Ultrafilter.eventually_or.mp o with z|z
    · exact axis h u q (z.mono fun i l => by unfold key at l; simp [reserve,bank,l])
    · refine axis h v ?_ (z.mono fun i l => by unfold key at l; simp [reserve,bank,not_le.mpr l])
      exact (z.and w).mono fun _ x => x.2.resolve_right x.1.asymm
  refine ⟨⟨d,u,?_⟩,⟨d,v,?_⟩⟩
  · filter_upwards [q] with i l
    simp only [lot,reserve,bank,decide_eq_true_eq,Stamp.text]
    split
    · exact lead le_rfl (.inl l)
    · exact lead (le_of_not_ge ‹_›) (.inl l)
  · filter_upwards [w] with i l
    simp only [lot,reserve,bank,decide_eq_true_eq,Stamp.text]
    split
    · exact lead ‹_› l
    · exact lead le_rfl (.inl (l.resolve_right (not_lt_of_ge (le_of_not_ge ‹_›))))

theorem before_reserve {Y}
    (u : s.Before Y a.text) (v : s.Before Y c.text)
    (r : ∀ᶠ i in s.U.f, (Y i).Regular) : s.Before Y (lot (reserve s a c)) := by
  filter_upwards [u,v,r] with i x y z
  rw [lot,reserve,bank,pool_lot]
  split
  · exact Marker.before_bank z x
  · exact Marker.before_bank z y

private theorem basin {L}
    (h : ∀ {Z}, Early s Z → s.Before Z L) : Basin s (fun X => s.Before X L) where
  mono u e := (u.and e).mono fun _ x => x.1.mono x.2 (by rfl)
  union u v := (u.and v).mono fun _ x => x.1.union_left x.2
  early := ⟨_,Buffered.empty,fun z _ => h z⟩

namespace Spoke

variable (p : Spoke s b a t)
include p

theorem ahead : Basin s (Ahead s b a) := by
  refine (basin ?_).inter (basin ?_)
  · intro Z z
    filter_upwards [z,p.stamp,p.allowed.valid] with i k m v
    intro _ x _ y
    obtain ⟨j,y⟩ := Bank.mem_union.mp y
    exact k ((b i).mark j) m.1 (((b i).subset j).trans v) m.2 _ x _ y
  · intro Z z
    filter_upwards [z,p.ticket.mark,p.ticket.allowed.valid] with i k m v
    exact k _ m.1 v m.2

def front (b : I → Bank) (a : Stamp M) (i) := face (b i) (a.mark i)

theorem front_allowed : Allowed s.U s.K s.F (front b a) :=
  p.ticket.allowed.union p.allowed

theorem front_spare : RoleSpare s.U (front b a) :=
  p.ticket.spare.union p.spare

theorem front_width : ∀ᶠ i in s.U.f, (front b a i).width = 0 := by
  filter_upwards [p.lead] with i k
  unfold lot Stamp.text at k
  rw [front,face,Tokens.width_union k.disjoint.symm,Marker.width,Bank.width,zero_add]

theorem fits : ∀ᶠ i in s.U.f, (b i).Fits (s.K i) (front b a i) (a.mark i) := by
  filter_upwards [p.stamp,p.ticket.mark,p.lead] with i x y z
  exact ⟨x.1.trans y.1.symm,Finset.subset_union_right,z⟩

theorem test {R} (h : 0 ≤ R) :
    ∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (front b a i) (a.mark i) := by
  filter_upwards [p.front_allowed.valid,p.front_allowed.fits,p.front_width,p.lead,
    p.ticket.mark] with i v f w k m
  exact ⟨⟨v,f,by rw [w]; exact s.F.supports_zero,fun _ => by rw [w]; rfl,
    fun _ => by simpa [Tokens.widthR,w] using h⟩,(Kit.marked_word ..).union k,m.1⟩

end Spoke

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw
