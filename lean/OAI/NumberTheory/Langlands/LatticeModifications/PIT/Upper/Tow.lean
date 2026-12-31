module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Float
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cabin
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.ReadAll

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Using escorts, transport any failure past a finite reserve.
-/

open Program cpx

lemma own_set {S : Set e.Packet} (f : S.Finite) :
    ∃ A, Own e A ∧ ∀ p ∈ S, In e.st (addr p) A := by
  have := f.to_subtype
  obtain ⟨A,o,i⟩ := owns_family _ (fun p : S => own p.val)
  exact ⟨A,o,fun p h => i ⟨p,h⟩⟩

namespace Audit

variable [MoritaLaw] {c : Course e} {t : Stamp M} {h : Heading D ι} {r : Reader M D}
  (a : Audit c h t r) {X : c.test.Tw.Obj} {S : Set e.Packet}

def Error (X : c.test.Tw.Obj) (S : Set e.Packet) (P : Set (Entry I D)) :=
  ∃ x : Moor e t, (a.page x).Bad X ∧ ∀ p ∈ S, x.has p ∧ x.tag p ∈ P

lemma tow_step {P Q} (w : Voyage.Step e h t c.invites P Q) (f : S.Finite)
    (z : a.Error X S P) : a.Error X S Q := by
  obtain ⟨x,z,d⟩ := z
  -- Ask for freshness against X, S and x.
  obtain ⟨B,b,i⟩ := own_set (f.union (Set.finite_range X.cell))
  obtain ⟨r,thin,C,_,_,_,F,_,s,m,Y,rfl⟩ := vessel X
  obtain ⟨l,u,k,v,pre,g,adv,live⟩ := w _ (b.spare.roleSpare.union x.ok.parcel.regular.spare)
    r thin
  have fresh : Away e.st l.all B := (Away.symm v).of (.left ..)

  have fits : x.fits l.all :=
    ⟨((Away.symm v).of (.right ..)).symm,by rw [x.at_stamp]; exact pre⟩
  -- Obtain tide and float this context.
  have tide : Tide l F :=
    ⟨a.basic,u,fun j => fresh.of (i _ (.inr (m j))),r,thin,s,g⟩
  have dom j : x.dom h (F.obj j) := by
    obtain ⟨j,h⟩ := m j; rw [← h]; exact z.choose j
  obtain ⟨q,hq,bad⟩ := a.float x dom tide k
    (fun v => fits.mono (.of_forall (use_all l v)))
    (fun i => live _ (x.supports _) (dom i).2) Y z
  refine ⟨_, bad, fun p hp => ⟨x.fits_add _ (d p hp).1 ?_,?_⟩⟩
  · exact ((fresh.of (i _ (.inl hp))).symm.of (.of_forall (use_all l q))).symm
  · rw [Moor.tag_add]; exact adv _ (d p hp).2 _ hq

lemma tow {P Q} (w : Voyage.Escorts e h t c.invites P Q) (f : S.Finite) :
    a.Error X S P → a.Error X S Q := by
  induction w with
  | done v =>
    exact fun ⟨_,z,d⟩ => ⟨_,z,fun p hp => ⟨(d p hp).1,v (d p hp).2⟩⟩
  | step v _ ih => exact fun z => ih (a.tow_step v f z)


lemma past (f : S.Finite) (x : Moor e t) (z : (a.page x).Bad X)
    (d : ∀ p ∈ S, x.has p) :
    ∃ y : Moor e t, (a.page y).Bad X ∧ ∀ p ∈ S, (a.page y).dom p := by
  obtain ⟨y,w,u⟩ := a.tow
    (a.climbs _ (f.image x.tag) (by rintro _ ⟨_,_,rfl⟩; exact x.supports _) 0)
    f ⟨x,z,fun p hp => ⟨d _ hp,_,hp,rfl⟩⟩
  exact ⟨y,w,fun p hp => ⟨(u p hp).1,(u p hp).2.1⟩⟩

end Audit

variable [MoritaLaw] {c : Course e}

theorem witnessed {X} (z : c.test.null X) :
    ∃ S : Set e.Packet, S.Finite ∧
      ∀ {t h r} (a : Audit c h t r) (x : Moor e t),
        (∀ p ∈ S, x.has p) → ¬(a.page x).Bad X := by
  obtain ⟨S,f,w⟩ := c.test.finite_for_reading_all X z
  refine ⟨S,f,?_⟩
  intro t h r a x d bad
  obtain ⟨y,⟨_,b⟩,u⟩ := a.past f x bad d
  exact b (w (a.page y) (a.page_basic y) u).choose_spec

lemma Audit.valid {t h r} (a : Audit c h t r) (x : Moor e t)
    (g : x.Global e) : (a.page x).Valid := by
  intro X z d
  obtain ⟨_,_,w⟩ := witnessed z
  by_contra bad
  exact w a x (fun p _ => g.use _ p.ok) ⟨d,bad⟩


lemma Audit.full_valid {h r} {x : Context M D} (a : Audit c h x.stamp r)
    (inc : e.program.test.null ≤ c.test.null) (g : x.Global e)
    (p : r.Proper e x (x.live e h)) : (Reader.page p).Valid := by
  intro X z d
  exact a.valid ⟨x,g.toOK,rfl⟩ g _ (inc _ z) (fun i => g.domain_of_live (d i))

theorem valid_verified (b : e.Basic) (w : e.Rise) {r : Reader M D}
    (v : r.Verified e) {x : Context M D} (g : x.Global e) :
    (Reader.page (v.global g)).Valid :=
  (audited_full b w v g.stamp).full_valid le_rfl g _


end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
