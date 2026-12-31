module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneRill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastShift
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneCoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Filing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Partners
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastAssay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-!
# Using pulses to clear

For unary clearance it suffices, after an inventory and a family of trials
on one stair, to move to a diagonal trial admitting a raw offer with
vacant pulse. That pulse then gives a rank switch, and fee-paid lifts
and residuals clear the challenge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

namespace Rill

variable {e : Edict M D ι} {o : Office M D} (p : Rill e o)
variable {t : Term I D} (c : Challenge M t)

/-- Delivered drafts after a drift. -/
def Floats (e : Edict M D ι) (o : Office M D) (c : Challenge M t) (a : Stair M) :=
  ∃ w : Entry I D, a.Cash e.st w ∧ (w+t.tag).WhiteBlank ∧
    ∃ b : c.Offer e.region (a.sample w).caster.text,
      b.Backed ∧ (∀ᶠ i in e.st.U.f, b.Wins (c.request o w.yaw) i) ∧
        Vacant e.st o.lamp (Pulse.coin b.pulse o.toViewer)

/-- Floatation law to be proved. -/
def Buoyant :=
  ∀ {t} (c : Challenge M t), c.Valid e → ∀ a, c.Hosted e a →
    (∀ᶠ n in atTop, c.Preview e.st o
        ((a.sample (p.d t.tag n)).caster.sheet M) a.stamp.mark) →
    Floats e o c a

variable {c p}

private theorem fires (k : Keystone e o) {j} {y} (m : MarkedFee e.st e.head y)
    {f : Shot M y.box}
    (h : Through e.st.U o.toViewer (o.duo.cut y.tag.yaw j) f (padlock e.region y.box)) :
    e.fired j y f :=
  k.basis.fired _ _ _ ⟨m,_,
    k.aboard.toFoundation.wealth.padlock_valid
      (m.toClear.onBook (k.basic.heading.bright m.live).1.nonneg) k.basic.bank, h⟩

structure Pilot (e : Edict M D ι) (o : Office M D) (R : Reader M D) : Prop where
  verified : R.Verified e
  preview {t : Term I D} {c : Challenge M t} {x : TestCase M D} :
    c.Valid e → c.Placed e x → c.Solved R x.ctx →
    c.Preview e.st o (x.caster.sheet M) x.stamp.mark

private theorem Buoyant.file (h : p.Buoyant) (k : Keystone e o)
    {R : Reader M D} (l : Pilot e o R) (v : c.Valid e)
    (s : c.Passes e p.d (fun r => r = R)) :
    c.Filed e True := by
  intro A u
  obtain ⟨a,r,hst,q⟩ := s.stair k.basic v u
  have pr : ∀ᶠ n in atTop, c.Preview e.st o
      ((a.sample (p.d t.tag n)).caster.sheet M) a.stamp.mark := by
    filter_upwards [q] with n q
    have cash := p.cash r v.start.approaches.supports n
    exact l.preview v
      (hst.place k.basic v cash (p.d_live _ _)) (q cash _ rfl)
  obtain ⟨w,g,z,b,bk,bw,bv⟩ := h c v a hst pr
  have wl : e.head.lab (w+t.tag) = 0 := by
    rw [Heading.lab,z.1,z.2]
    exact k.basic.heading.lab_zero (I := I)
  have aReady := r.trial w g
  refine ⟨_,aReady.caster,TestCase.caster_apart (r.start w g),fun _ => wl,
    b.pulse,?_,b.lift,?_,?_⟩
  · have l := hst.start.start w g
    rw [Term.sheet_use] at l
    exact k.switch b.pulse (aReady.inked_term v.start l).1 z
      (Pulse.IssuedAt.uses (.of_forall bk.pulse)) bv
  · intro j
    have m := ((hst.port j).sees k.basic g v.start.approaches.supports
      (Or.inr wl) (v.port j)).markedFee aReady
    refine ⟨fires k m (bw.mono fun i h => h.lift j),.of_forall (bk.lift j),?_⟩
    change e.guard.OK _ _
    rw [k.guard]
    exact Guard.ok_any _
  · intro j
    have m := ((hst.dest j).sees k.basic g v.start.approaches.supports
      (Or.inr wl) (v.dest j)).markedFee aReady
    exact fires k m (bw.mono fun i h => h.change j)

end Rill

theorem Challenge.Reversed.toReversal {t : Term I D} {c : Challenge M t}
    {e : Edict M D ι} {flat} (h : c.Reversed e flat) : c.Reversal e := by
  intro A a r v
  obtain ⟨x,y,z,⟨u,g,h,i,_,w⟩,_,k⟩ := h A a r v
  exact ⟨x,y,z,⟨u,g,h,i,w⟩,k⟩

theorem Edict.Turns.toSwitching {e : Edict M D ι} {flat} (h : e.Turns flat) :
    e.Switching := by
  intro t p v w a b
  obtain ⟨x,y,z,s,g,m,_⟩ := h t p v w a b
  exact ⟨x,y,z,s,g,m⟩

theorem Rill.Buoyant.kept_via
    {e : Edict M D ι} {o : Office M D} {p : Rill e o}
    (h : p.Buoyant) (k : Keystone e o) {R : Reader M D} (l : Rill.Pilot e o R) :
    Kept e (fun r => r = R) := by
  have hr : ∀ r, r = R → Reader.Verified r e := by
    rintro _ rfl
    exact l.verified
  have g := k.coiner.partners k.basic k.inj True
  exact ⟨⟨k.basic,k.rise,g.turns.toSwitching,hr,p.d,p.near,fun _ _ v s =>
      ((h.file k l v s).reversed k.basic g v).toReversal⟩,
    k.basic,k.rise,g.turns,hr,p.d,p.near,fun _ _ v s =>
      (h.file k l v s.passes).reversed k.basic g v⟩

theorem Rill.Buoyant.kept [Serre.Available.{0}]
    {e : Edict M D ι} {o : Office M D} {p : Rill e o}
    (h : p.Buoyant) (k : Keystone e o) (l : o.Laws e) :
    Kept e (fun r => r = o.reader e.st.U) := by
  exact h.kept_via k ⟨l.verified k.aboard.pad k.basic.heading,
    fun v x b => l.preview k.aboard.pad k.basic.heading v x b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
