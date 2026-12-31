module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Platform
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Weak
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Single
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Spray
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot.OpenSlot

/-!
# First coupon mechanism via picker economics and base invoice
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Peak Rees Wall

variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {M : Machine I} {x y : Pod S M} {v : Arena S M}

open Cuisine

lemma Slot.lift {s : PIT.Station I} {A : I → Tokens} {m z} {E : Battery M} {c}
    (g : Slot s A m z E c) (t : Turret) :
    Slot (M := t.machine M) (t.station s) (A ∘ Prod.snd) (m ∘ Prod.snd) z
      (fun i => E i.2) c := by
  have k := g.lit
  have q := t.snd s.U
  have u := (g.repad le_rfl s.starts).lit.width
  refine ⟨?_, q.eventually g.fare, g.tends.comp q⟩
  exact {
    white := k.white
    width := ⟨u.supports,q.eventually u.current,q.eventually u.le,
      fun a b e => q.eventually (u.upper a b e)⟩
    allowed := Turret.allowed_up k.allowed
    marked := q.eventually k.marked
    gate := q.eventually k.gate
    trim := Eventually.of_forall fun _ => k.roleSpare
    plain := q.eventually k.plain
    forMark := q.eventually k.forMark
    strip := q.eventually k.strip
    roleSpare := Turret.buffered_up k.roleSpare
  }

variable {H : Heart} {K : Type} {B : Bourse x y H K} {p : Duo x y v} {L : Lamps M} {P : v.Envelope L}
    {n : ℕ}
    {Ym : Fin n → I → Tokens} {G : Battery M}


abbrev crest (P : v.Envelope L) := P.spectrum.lease Arena.Envelope.selection v.st

def yawPair (p : Duo x y v) (q : Seat x y) : v.Yaw :=
  (v.legacy p.left).yaw q.a + (v.legacy p.right).yaw q.b

private lemma yaw_tag {q q' tick : Seat x y} (hop : Seat.Hop tick q q')
    (p : Duo x y v) (a b : Batch M.N) (j : ℚ) :
    (Bracket.tag p (q'.bracket b) j).yaw = (Bracket.tag p (q.bracket a) j).yaw + yawPair p tick := by
  change Bracket.angle v j + (v.legacy p.left).yaw q'.a + (v.legacy p.right).yaw q'.b =
    (Bracket.angle v j + (v.legacy p.left).yaw q.a + (v.legacy p.right).yaw q.b) + _
  rw [hop.astep,hop.bstep,map_add,map_add,← add_assoc (Bracket.angle v j)]
  exact add_add_add_comm ..

variable [Serre.Available.{0}] [Payroll.SingleLaw] {f : ∀ j, StepOp (Ym j) G}

abbrev Offers (P : v.Envelope L) (p : Duo x y v)
    (t : Seat x y) (f : ∀ j, StepOp (Ym j) G) :=
  ∀ k, RunsFee v.st v.st.Open (P.office k).duo v.head t.cost (yawPair p t)
    (fun j => Op.ofStep (v.liftStep (f j)))

omit [Payroll.SingleLaw] in
private lemma final_read {p' : High v} {R : Crown v} {h : ℚ}
    (valid : B.Valid p p' R) (pos : 0 < h)
    (bills : Settles B p) (a : Vtx n → Bracket x y)
    (e : ∀ u w, Edge u w → Lots (a u) (a w))
    (o : ∀ u, (a u).Open p h)
    (pay : ∀ u w ε, B.pays (a u) (a w) (e u w ε))
    (diamond : ∀ᶠ i in v.wharf.st.U.f,
      (⟨fun u => (a u).box,e⟩ : Cuisine.Box M n).Diamond i)
    (spray : ∀ j : Rees.Window h,
      Spray p' R (fun u => Bracket.upper p (a u) j)
        (fun u w ε => Bracket.amplify v (e u w ε))) :
    Receipt B p p' h a e :=
  Receipt.by_transfer valid pos o
    (fun u w ε => ⟨pay u w ε, fun j => (spray j).passes u w ε⟩)
    (bills pos a e o pay diamond)
    (spray ⟨h,pos,le_rfl⟩).clears

lemma coupon {t : Seat x y}
    (fit : p.Loose) (polish : P.Polish)
    (valid : B.Valid p (crest P) P.reader)
    (bills : Settles B p) (sends : SendsTick B p t f)
    (ped : RankOne M v.wheel.U G) (offer : Offers P p t f) :
    Coupon B p (crest P) t f := by
  intro h pos q seats hop A m E c g
  let Z := strideBox f A E
  let a u := (q u).bracket (Z.obj u)
  have o u : (a u).Open p h := (g.slot u).opened (seats u)
  have pay u w e : B.pays (a u) (a w) (Z.edge u w e) :=
    sends pos (seats u) (seats w) (hop u w e) (g.slot u) (g.slot w) _
      (g.paves.mono fun _ r => r u w e)

  let Z' := strideBox (fun j => v.liftStep (f j)) (fun u => A u ∘ Prod.snd) (v.liftBattery E)
  have spray (j : Rees.Window h) :
      Spray (crest P) P.reader (fun u => Bracket.upper p (a u) j)
        (fun u w e => Bracket.amplify v (Z.edge u w e)) := by
    let tgs u := Bracket.tag p (a u) j
    refine spray_admits polish Z' tgs
      (fun u => (o u).wvaluable fit j) fun k => ?_
    have l u : v.head.live (q u).cost (tgs u).yaw := by
      have r := (o u).wlive fit j
      unfold Heading.Live at r
      rw [Bracket.width_tag] at r
      exact r
    have full := ((show P.spectrum.Laws _ _ from polish).pickLaws k).full
    have snd := v.turret.snd v.wheel.U
    exact admits_slot (E := v.liftBattery E) _ (offer k) full l (fun u => fit.saddle.mount.zone (l u))
      (fun u w e => ⟨(hop u w e).cost,yaw_tag (hop u w e) p (Z.obj u) (Z.obj w) j⟩)
      (fun u => (g.slot u).lift _)
      (snd.eventually g.paves) (snd.eventually ped)

  exact final_read valid pos bills a Z.edge o pay g.diamond spray

theorem capsule
    (fit : p.Loose) (polish : P.Polish)
    {c : Caller x L} {d : Caller y L}
    (left : Arena.Platform P p.left c)
    (right : Arena.Platform P p.right d)
    (valid : B.Valid p (crest P) P.reader)
    (h : Invoice B p c.schedule d.schedule) :
    Capsule B p (crest P) c.schedule d.schedule where
  left := by
    intro N A E f w a g
    refine coupon fit polish valid h.bills (h.left g) ?_ ?_
    · show RankOne M v.wharf.st.U E
      rw [fit.left.uf]
      exact g.setup.rank
    · unfold Offers
      rw [Seat.left_cost]
      simp only [yawPair,Seat.left,map_zero,add_zero]
      exact left _ f g.setup g.authorized
  right := by
    intro N A E f w a g
    refine coupon fit polish valid h.bills (h.right g) ?_ ?_
    · show RankOne M v.wharf.st.U E
      rw [fit.right.uf]
      exact g.setup.rank
    · unfold Offers
      rw [Seat.right_cost]
      simp only [yawPair,Seat.right,map_zero,zero_add]
      exact right _ f g.setup g.authorized
