module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Scrip
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader.Page

/-!
Positive pad for seed charge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Limits Shuttle Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk


variable {s t : w.Seed} {z : Stamp B} {a : v.Bids} {P : High v} {R : Crown v}
  {q d : (v.edict a).Packet}

structure Echo (w : Kiosk B) : Prop where
  onto : ∀ {s t : w.Seed}, s.Forward t → ∀ f : s ⟶ t, ∃ σ, Represents σ f

open Classical in
def tx (e : w.Echo) (p : Duo x y v) (z : Stamp B) (R : Crown v)
    (q) (f : s ⟶ t) : R.obj (w.parcel p z s q) ⟶ R.obj (w.parcel p z t q) :=
  if h : s.Forward t then send p z R q (e.onto h f).choose else 0

namespace Ready

variable (u : w.Ready p) (f : w.Sibling (v := v) z) (c : w.Credit (x := x) (y := y) a P R)
  (e : w.Echo)
include u f c

lemma cash (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q)
    (h : s.Forward t) {g : s ⟶ t} {b} (k : Ticket v g b) :
    tx e p z R q.val g = R.map _ _ (cash p z q.val b) := by
  rw [tx, dite_eq_left h]
  apply u.payload_eq f c hs ht h
  exact u.cash_fleck _ ((e.onto h g).choose_spec.ticket v) k q.val

lemma send_eq (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q)
    {σ} {g : s ⟶ t} (k : Represents σ g) :
    tx e p z R q.val g = send p z R q.val σ :=
  u.cash f c e hs ht (forward_of_arrow σ) (k.ticket v)

lemma tx_zero (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q) :
    tx e p z R q.val (0 : s ⟶ t) = 0 := by
  by_cases h : s.Forward t
  · rw [u.cash f c e hs ht h (ticket_zero ..), Kiosk.cash_zero]
    exact (c.reads.zero _ _ (u.lit f hs) (u.lit f ht)).2
  · rw [tx, dite_eq_right h]

lemma tx_id (hs : w.LitPair p a z s q) :
    tx e p z R q.val (𝟙 s) = 𝟙 _ := by
  rw [u.cash f c e hs hs (.refl _) (ticket_id ..), cash_id]
  exact (c.reads.id _ (u.lit f hs)).2

lemma tx_add (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q) (g j : s ⟶ t) :
    tx e p z R q.val (g+j) = tx e p z R q.val g + tx e p z R q.val j := by
  by_cases h : s.Forward t
  · have i := (e.onto h g).choose_spec.ticket v
    have k := (e.onto h j).choose_spec.ticket v
    rw [u.cash f c e hs ht h (i.add k), cash_add, u.cash f c e hs ht h i, u.cash f c e hs ht h k]
    have pass := u.payload_pass f c hs ht h
    exact (c.reads.add (u.lit f hs) (u.lit f ht) (pass _) (pass _)).2
  · simp [tx,h]

lemma tx_comp {r} (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q)
    (hr : w.LitPair p a z r q) (g : s ⟶ t) (j : t ⟶ r) :
    tx e p z R q.val (g ≫ j) = tx e p z R q.val g ≫ tx e p z R q.val j := by
  by_cases h : g = 0
  · rw [h, zero_comp, u.tx_zero f c e hs hr, u.tx_zero f c e hs ht, zero_comp]
  by_cases k : j = 0
  · rw [k, comp_zero, u.tx_zero f c e hs hr, u.tx_zero f c e ht hr, comp_zero]
  have h' := Yard.forward h
  have k' := Yard.forward k
  have i := (e.onto h' g).choose_spec.ticket v
  have l := (e.onto k' j).choose_spec.ticket v
  rw [u.cash f c e hs hr (h'.trans k') (i.seq l), cash_seq,
    u.cash f c e hs ht h' i, u.cash f c e ht hr k' l]
  exact (c.reads.seq (u.lit f hs) (u.lit f ht) (u.lit f hr)
    (u.payload_pass f c hs ht h' _) (u.payload_pass f c ht hr k' _)).2

omit u f in
lemma verified : R.Verified (v.edict a) := by
  exact ⟨c.checks,P,c.passage,c.reads⟩

lemma proper (s) :
    R.Proper (v.edict a) (w.context p z s) (w.LitPair p a z s) :=
  (verified c).global (u.joint_global f a s)


end Ready

def entry (p : Duo x y v) (a : v.Bids) (R : Crown v) (z : Stamp B) (s : w.Seed)
    {i j : (v.edict a).Packet} (g : i ⟶ j) :
    R.obj (w.parcel p z s i.val) ⟶ R.obj (w.parcel p z s j.val) :=
  R.view (v.edict a) (w.context p z s) g

namespace Ready

variable (u : w.Ready p) (f : w.Sibling (v := v) z) (c : w.Credit (x := x) (y := y) a P R)
  (e : w.Echo)
include u f c

lemma commute (h : s.Forward t) (hs : w.LitPair p a z s q) (hd : w.LitPair p a z s d)
    (g : s ⟶ t) (k : q ⟶ d) :
    tx e p z R q.val g ≫ entry p a R z t k =
    entry p a R z s k ≫ tx e p z R d.val g := by
  rw [tx, tx, dite_eq_left h, dite_eq_left h]
  exact u.cross f c _ hs hd ((v.edict a).program.go_rep k)

lemma sent_zero (t : w.Seed) (hs : w.LitPair p a z s q) :
    tx e p z R q.val (0 : s ⟶ t) = 0 := by
  by_cases h : s.Forward t
  · exact u.tx_zero f c e hs (u.lit_forward h hs)
  · rw [tx, dite_eq_right h]

lemma entry_id (hs : w.LitPair p a z s q) : entry p a R z s (𝟙 q) = 𝟙 _ :=
  (u.proper f c s).id q hs

lemma entry_comp {b} (hs : w.LitPair p a z s q) (hd : w.LitPair p a z s d)
    (hb : w.LitPair p a z s b) (g : q ⟶ d) (k : d ⟶ b) :
    entry p a R z s (g ≫ k) = entry p a R z s g ≫ entry p a R z s k :=
  (u.proper f c s).comp g k hs hd hb

@[instance_reducible]
def page (u : w.Ready p) (f : w.Sibling (v := v) z) (c : w.Credit (x := x) (y := y) a P R)
    (e : w.Echo) :
    Pad (w.LitPair p a z) ⥤ R.heart.C where
  obj b := R.obj (w.parcel p z b.s b.x.val)
  map {b d} g := tx e p z R b.x.val g.s ≫ entry p a R z d.s g.x
  map_id b := by
    change tx e p z R b.x.val (𝟙 b.s) ≫ entry p a R z b.s (𝟙 b.x) = _
    rw [u.tx_id f c e b.ok, u.entry_id f c b.ok, Category.id_comp]
  map_comp {b d r} g k := by
    change tx e p z R b.x.val (g.s ≫ k.s) ≫ entry p a R z r.s (g.x ≫ k.x) = _
    by_cases h : g.s = 0
    · rw [h, zero_comp, u.sent_zero f c e _ b.ok, u.sent_zero f c e _ b.ok,
        zero_comp, zero_comp, zero_comp]
    by_cases l : k.s = 0
    · rw [l, comp_zero, u.sent_zero f c e _ b.ok, u.sent_zero f c e _ d.ok,
        zero_comp, zero_comp, comp_zero]
    have i := Yard.forward l
    have m := u.lit_forward (Yard.forward h) b.ok
    have n := u.lit_forward i m
    rw [u.entry_comp f c n (u.lit_forward i d.ok) r.ok, u.tx_comp f c e b.ok m n,
      Category.assoc, ← Category.assoc (tx e p z R b.x.val k.s),
      u.commute f c e i m d.ok, Category.assoc, Category.assoc]

lemma page_col (hs : w.LitPair p a z s q) (ht : w.LitPair p a z t q) (g : s ⟶ t) :
    (u.page f c e).map (X := ⟨s,q,hs⟩) (Y := ⟨t,q,ht⟩) ⟨g,𝟙 q⟩ =
    tx e p z R q.val g := by
  change tx e p z R q.val g ≫ entry p a R z t (𝟙 q) = _
  rw [u.entry_id f c ht, Category.comp_id]

lemma page_row (hs : w.LitPair p a z s q) (hd : w.LitPair p a z s d) (g : q ⟶ d) :
    (u.page f c e).map (X := ⟨s,q,hs⟩) (Y := ⟨s,d,hd⟩) ⟨𝟙 s,g⟩ =
    entry p a R z s g := by
  change tx e p z R q.val (𝟙 s) ≫ entry p a R z s g = _
  rw [u.tx_id f c e hs, Category.id_comp]

lemma page_eval (s : w.Seed) :
    Pad.row _ s ⋙ u.page f c e = (Reader.page (u.proper f c s)).eval := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro q d g
  refine (u.page_row f c e q.ok d.ok g).trans ?_
  change entry p a R z s g = 𝟙 _ ≫ entry p a R z s g ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

lemma page_bi : Pad.Bi (u.page f c e) where
  row s := by
    rw [u.page_eval]
    exact (Reader.page _).add
  col x := by
    constructor
    intro s t g k
    have n (f' : s ⟶ t) := u.page_col f c e s.ok t.ok f'
    exact (n _).trans ((u.tx_add f c e s.ok t.ok _ _).trans
      (congrArg₂ (· + ·) (n g).symm (n k).symm))

end Ready
end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
