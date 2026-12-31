module

public import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Law
import OAI.NumberTheory.Langlands.LatticeModifications.Littoral.Lagoon
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareFluent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneRill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SurgeSlip
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneCoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastAssay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport

/-!
# Diode

A reversal on any stair.

* Test on a stair, issuing drafts at each requested displacement.
* Their trims are patient by solvability, thus pulses after the ticket
  are a surge as displacements go to zero.
* On a slow diagonal the pulse is a rank switch, and the change remains
  zero at viewer. We give the diagonal lifts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Littoral

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {w : Wharf M} {v : Viewer M} {d : Shifts I Idle}
variable {t : Term I Idle} {c : Challenge M t} [Serre.Available.{0}]

omit [Serre.Available.{0}] in
private theorem support {p q} {f : MX M p q} (h : f.Uses w.st.U w.region)
    (m : ∀ i, M.Mask i) (X) :
    ∀ᶠ i in w.st.U.f, (M.bench i).s.Supports (w.region i)
      ((f.wl X).fire i (m i)) := by
  filter_upwards [h.wl X] with i k
  exact M.supports_fire _ _ (k _)

private theorem shore (u : Ready w v) {a₀ : Stair M}
    (h : Trials w v d c a₀) {X y m}
    (a : apartFrom w.st X t.text)
    (g : Dyed w.st y (together X t.text) m) :
    ∀ᶠ i in w.st.U.f, Shore v c w.region i (X i) := by
  filter_upwards [u.key.basic.bank,a,
    g.slip u.key.aboard.toFoundation.wealth u.key.basic.bank,
    eventually_all.mpr fun k => support (h.aim k) v.mask (Batch.text M X),
    eventually_all.mpr fun k => eventually_all.mpr fun j =>
      support (h.via j k) v.mask (Batch.text M X)] with i b f g k l
  exact ⟨b,u.key.aboard.furnished i,f,g.2,k,l⟩


omit [Serre.Available.{0}] in
private theorem nearby (v : Viewer M) (c : Challenge M t) (i : I)
    (a b : Sheet M.N Idle) (h : a.box i = b.box i) :
    shortage v c a i = shortage v c b i := by
  let f (p : Pkt (M.N i) Grade) : Scan (v.lamp i).C c.src c.tgt := {
    x := (v.lamp i).eval (M.wire i (p.mul ((t.sheet M).box i)))
    p := fun j => (v.lamp i).eval (M.wire i (p.mul ((c.port j).box i)))
    q := fun k => (v.lamp i).eval (M.wire i (p.mul ((c.dest k).box i)))
    aim := fun k => (v.lamp i).eye.map (M.fire i (((c.aim k).val i (v.mask i)).wl p))
    via := fun k j => (v.lamp i).eye.map (M.fire i (((c.via j k).val i (v.mask i)).wl p))
  }
  exact congrArg (fun p => (v.lamp i).gap ⊤ (f p).cut) h

private theorem patient (u : Ready w v) (x : TestCase M Idle) (a : x.Ready w.st w.roles)
    (g : Solved w.st v c x.ctx)
    (z : ∀ᶠ i in w.st.U.f, Shore v c w.region i (x.caster.text i)) :
    Patient w.st v.lamp x.stamp.mark (B := roots w.region (together x.caster.text t.text))
      (fun i => ((chop v c w.region x.caster.text).bid i (v.mask i)).coin) := by
  have f : unitFloor w.st v.lamp := u.key.floor
  refine patient_of_bids (U := fun _ => ⊤) (r := w.region)
    f (fun i => (u.dock.aboard.furnished i).toGood) ?_
    (Ble.cheap fun _ => le_top) (strip u.dock a.stamp a.fresh g)
  filter_upwards [z] with i k
  have b := chopSurf x.caster.text k (v.mask i)
  exact ⟨b.paid,b.loss.trans (nearby v c i (plank M (x.caster.text i)) (x.caster.sheet M) rfl).le⟩

variable {p : Rill (bare w v) (bareOffice w.st.F v)} {a : Stair M}

private theorem turn (u : Ready w v) (h : Trials w v p.d c a) :
    ∃ y : Entry I Idle, a.Cash w.st y ∧ (y+t.tag).WhiteBlank ∧
    ∃ b : c.Offer w.region (a.sample y).caster.text,
      b.Backed ∧ Vacant w.st v.lamp (Pulse.coin b.pulse v) ∧
      ∀ k, ∀ᶠ i in w.st.U.f, v.map (b.change k) i = 0 := by
  have r := h.stair
  have := r.ci
  let x := fun n => a.sample (p.d t.tag n)
  let X := fun n => (x n).caster.text
  let Y := fun n => together (X n) t.text
  have s := h.start.approaches.supports
  have cash (n) := p.cash r s n
  have ready (n) := r.trial _ (cash n)
  have start (n) := r.start _ (cash n)
  have d (n) : Dyed w.st (p.width n) (Y n) a.stamp.mark := by
    obtain ⟨b,k⟩ := (ready n).inked_term h.start (start n)
    have white := p.white n
    rw [← p.width_d t.tag n] at white ⊢
    exact b.dyed u.dock.aboard.toAdjusted white k
  have z (n) := shore u h (TestCase.caster_apart (start n)) (d n)
  let b := chop v c w.region
  have surge : Surge w.st v.lamp (Y := Y)
      (fun n => Pulse.coin (b (X n)).pulse v) := by
    let f (n) : Coins M (roots w.region (Y n)) :=
      fun i => ((b (X n)).bid i (v.mask i)).coin
    exact u.dock.aboard.toFoundation.calm.ticket
      (m := fun _ => a.stamp.mark) (f := f)
      u.dock.aboard.toAdjusted (fun i => (u.dock.aboard.furnished i).toGood)
      u.key.basic.bank u.dock.aboard.toFoundation.wealth
      (.of_forall d) p.small
      (h.solves.mono fun n j => patient u (x n) (ready n) (j (cash n)) (z n))
  have dr := p.drift r s
  have ld := Sluggish.yearly (.of_forall z)
  obtain ⟨k,tk,j⟩ := dr.and (ld.and surge.vacant)
  obtain ⟨a₁,a₂,a₃⟩ := j k tk (.of_forall fun _ => le_rfl)
  let Z := (a.sample (p.dx t.tag k)).caster.text
  refine ⟨_,a₁,p.dx_blank _ _,b Z,chopBacked ..,a₃,fun l => ?_⟩
  filter_upwards [a₂] with i e
  exact chopChange Z e l

private theorem lift_trials (u : Ready w v) (h : Trials w v p.d c a) :
    Lifted w v c a := by
  obtain ⟨y,m,blank,j,bk,vac,zero⟩ := turn u h
  have w₀ := h.stair.trial _ m
  exact ⟨_,m,blank.1,
    j.pulse,u.key.switch j.pulse (w₀.inked_term h.start (h.stair.start _ m)).1 blank
      (Pulse.IssuedAt.uses (.of_forall bk.pulse)) vac,j.lift,
    fun i => .of_forall (bk.lift i),zero⟩

omit [Serre.Available.{0}] in
public theorem diode : Diode where
  clears u := u.key.rill.elim fun p => ⟨p.d,p.near,fun _ _ => lift_trials u⟩
  press {I M w v} u := by
    let e := bare w v
    have k := u.key
    intro r h
    let z i := e.region i \ r i
    let f (i : I) (Y : Tokens) := Classical.epsilon fun g =>
      Mint M i Y g ∧ (M.bench i).s.Supports (z i) g
    refine ⟨fun i Y _ => f i Y, fun Y x t b g eg => ?_⟩
    have hf : ∀ᶠ i in e.st.U.f, ∀ a,
        Mint M i _ (g i a) ∧ (M.bench i).s.Supports (z i) (g i a) := by
      filter_upwards [eg,h,k.basic.bank] with i eq sm bank
      intro a
      rw [eq]
      exact Classical.epsilon_spec
        (mint_bank (k.aboard.furnished i).supply (bank.sdiff sm) (Y i))
    have q : Pulse.IssuedAt g e.st.U z := hf.mono fun _ f a => (f a).2
    refine ⟨k.switch g t ⟨b, Subsingleton.elim _ _⟩
        (q.uses.mono (.of_forall fun _ => sdiff_le)) ?_,
      q.uses.mono (.of_forall fun _ => by simp [z,sdiff_eq])⟩
    apply k.aboard.toFoundation.vacant t.usage.toAllowed
    · rw [← b]
      exact t.toWordTag.approaches_word
    · exact hf.mono fun _ f => (f _).1

end OAI.NumberTheory.Langlands.LatticeModifications.Littoral
