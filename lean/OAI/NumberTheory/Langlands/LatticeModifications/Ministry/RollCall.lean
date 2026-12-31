module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Appoints
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Whistle
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Coining
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating.Vacancy
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Operating.Tuning
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Lightwell
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Contract

/-!
# Roll call for an appointment

Use wheel daybreak and per-month outcomes.
Stock specified uniformly before considering any pick.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : PIT.Station I}
namespace Floor

lemma Receives.daybreak [Serre.Available.{0}] {Q : Floor r h e} {paint offers allows}
    (s : Q.Receives paint offers allows) :
    ∃ l, Daybreak r.U r.K r.F l := by
  have o := s.vetted.operating
  have p := o.basic.printing
  obtain ⟨m,a⟩ := s.pin
  have ne : Q.D.Nonempty := by
    obtain ⟨i,⟨sl,v⟩,k⟩ := ((a.slot.and a.allowed.valid).and p.kit).exists
    have h : (m i).slots.Nonempty := sl ▸ r.F.slots_nonempty o.nonempty
    obtain ⟨t,u⟩ : (m i).word.Nonempty := h.image _
    have z := k ▸ v u
    obtain ⟨_,t,_⟩ := Finset.mem_biUnion.mp z
    obtain ⟨_,v,_⟩ := Finset.mem_image.mp t
    exact ⟨_,v⟩
  have b := p.valid.daybreak o.covers ne
  exact ⟨_,b.growing,
    (b.has.and p.kit).mono fun _ a => a.2.symm ▸ a.1,
    (b.breaks.and p.kit).mono fun _ a => a.2.symm ▸ a.1⟩

end Floor
end

theorem AppointsKit.build [TreasuryKit] [WhistleKit.{0}] [PrintingKit] [CouponKit.{0}] :
    AppointsKit where

  appoints := by
    intro F _ _ S p l s Ω e I M L h r B v _ Q paint f θ u n offers allows pay t
    have o := pay.vetted.operating
    have ho (k) : Q.Holding paint f θ k (u k) := by
      have year := pay.operational.season t.frame (t.permit k)
      exact ⟨pay.vetted.paid, o, pay.operational.stable, t.frame,
        t.panels, t.lanes, t.calibrated, t.tiler k, year.1, year.2⟩
    exact {
      valid := {
        mount := t.calibrated.elim fun _ a => a.2.mount
        pad := o.gates.pad.le
        ahead := t.ahead
        early := pay.daybreak
        basic := t.basic
        aboard := o.aboard
        budget := t.budget
        month k := (ho k).valid
        dim _ := o.basic.eagle.dim.trans_le t.dim
      }
      issued := {
        hero k := (ho k).hero
        earn := ⟨Q.stock f θ,fun k =>
          (ho k).earn (pay.opened.operational.season t.frame (t.permit k).opened).1⟩
      }
      escort {x π d c i} ven valid user k := by
        have g : Q.Guided paint f θ k (u k) i π d c := ⟨ho k,ven,valid,user⟩
        exact ⟨g.road,g.mixed,g.clears⟩
      vacancy user := o.vacancy _ user.frame user.face user.kit
    }

end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
