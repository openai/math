module
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Luster
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Courier
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
Entrywise viewer certificate for seed payload
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Shuttle Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk

variable (v) {s t : w.Seed}

open scoped Ac

def Ticket (f : s ⟶ t) (b : MX B s.grain.box t.grain.box) :=
  ∀ᶠ i in w.hedge.st.U.f, ∀ k l,
    (w.viewer.lamp i).eye.map ((b.val i (v.mask i)).at k l).arr =
      (Yard.year f i).arr

lemma Represents.ticket {σ} {f : s ⟶ t} (h : Represents σ f) :
    Ticket v f σ.shoot.mx := by
  filter_upwards [h] with i hi
  exact fun _ _ => hi.symm

lemma ticket_zero (s t : w.Seed) : Ticket v (0 : s ⟶ t) 0 := by
  filter_upwards [Yard.year_zero s t] with i hi
  intros; rw [hi]
  exact Bench.Eye.map_zero _ _ _

lemma ticket_id (s : w.Seed) : Ticket v (𝟙 s) (MX.id _ _) := by
  filter_upwards [Yard.year_id s] with i hi
  rintro ⟨⟩ ⟨⟩
  rw [hi]
  unfold MX.id MX.val
  erw [Mat.id_same]
  exact Bench.Eye.Carries.id (w.viewer.lamp i).eye (B.R i) (s.grain.atom i)

variable {v}

lemma Ticket.add {f g : s ⟶ t} {b c} (h : Ticket v f b) (k : Ticket v g c) :
    Ticket v (f+g) (b+c) := by
  filter_upwards [h,k,Yard.year_add f g] with i hi ki e
  intro a l
  rw [e]
  exact (Bench.Eye.map_add _ _ _).trans (congrArg₂ (· + ·) (hi a l) (ki a l))

lemma Ticket.seq {z : w.Seed} {f : s ⟶ t} {g : t ⟶ z} {b c}
    (h : Ticket v f b) (k : Ticket v g c) :
    Ticket v (f ≫ g) (b.seq c) := by
  filter_upwards [h,k,Yard.year_comp f g] with i hi ki e
  intro a l
  rw [e]
  unfold MX.seq MX.val
  let : Unique (t.grain.box i).idx.el := inferInstanceAs (Unique Unit)
  rw [Mat.seq_at, Fintype.sum_unique]
  exact Bench.Eye.Carries.seq (hi a _) (ki _ l)

variable (p) (z : Stamp B)

def cash (q) (f : MX B s.grain.box t.grain.box) :
    MX (v.turret.machine B) (w.parcel p z s q).box (w.parcel p z t q).box :=
  ((((v.legacy p.left).act f).wr _).wl _).wr _

lemma cash_zero (s t : w.Seed) (q) :
    cash p z q (s := s) (t := t) 0 = 0 := by
  unfold cash
  rw [show (v.legacy p.left).act (0 : MX B s.grain.box t.grain.box) = 0 from rfl]
  rw [MX.wr_zero, MX.wl_zero, MX.wr_zero]
  rfl

lemma cash_id (s : w.Seed) (q) :
    cash p z q (s := s) (MX.id _ _) = MX.id _ _ := by
  unfold cash
  rw [show (v.legacy p.left).act (MX.id _ s.grain.box) = MX.id _ _ from rfl]
  rw [MX.wr_id, MX.wl_id, MX.wr_id]
  rfl

lemma cash_add (q) (f g : MX B s.grain.box t.grain.box) :
    cash p z q (f+g) = cash p z q f + cash p z q g := by
  rw [cash, show (v.legacy p.left).act (f+g) =
    (v.legacy p.left).act f + (v.legacy p.left).act g from rfl]
  rw [MX.wr_add, MX.wl_add, MX.wr_add]
  rfl

lemma cash_seq (q) {u : w.Seed} (f : MX B s.grain.box t.grain.box) (g : MX B t.grain.box u.grain.box) :
    cash p z q (f.seq g) = (cash p z q f).seq (cash p z q g) := by
  rw [cash, show (v.legacy p.left).act (f.seq g) =
    ((v.legacy p.left).act f).seq ((v.legacy p.left).act g) from rfl]
  rw [MX.wr_seq, MX.wl_seq, MX.wr_seq]
  rfl

variable {p}

theorem Ready.cash_fleck (u : w.Ready p) {f : s ⟶ t} {b c}
    (h : Ticket v f b) (k : Ticket v f c) (q) :
    w.Fleck v (cash p z q b - cash p z q c) := by
  filter_upwards [u.snd.eventually h, u.snd.eventually k] with i hi ki
  intro j r l
  erw [show (((cash p z q b - cash p z q c).val i j).at r l).arr = _ - _ from rfl,
    Bench.Eye.map_sub]
  apply sub_eq_zero.mpr
  have m : Bench.Eye.Sheen (w.viewer.lamp i.2).eye (b.val i.2 (v.mask _)) (c.val i.2 (v.mask _)) :=
    fun x y => (hi x y).trans (ki x y).symm
  exact ((m.wr _).wl _).wr _ r l

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
