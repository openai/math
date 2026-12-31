module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Report
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Coupons
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Transcript
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesRadio
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth.Initial
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth.JetLaw

/-!
# Printing the local rank report
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open PressureRoots

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
    {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    {w : Word l} {Λ : PressureRoots.Lab S p}
    {T : Crystal.Tuning}
    (rig : f.Rigorous) (box : Fleet.BoxLaw.{0} f T)
include rig box

private lemma sold {I : Type} {U : UFrame I} [U.CI] {y : ℕ → S.QuakeShape}
    (r : Station I l y) (A : Badges) (rv : r.Valid U A)
    (v : Viewport U) (hv : v.Thick) (e : I → f.Single) :
    let c := r.capsule (fun i => (e i).D) (f.gears S.chassis) ⊤ A
    ∃ hc : c.Valid U, ∀ s : Stand r.v A.slots, s.Good U r.v0.tariff → s.Staffed r A U →
      s.Upper r A v (c.book hc v).book.surface := by
  obtain ⟨_,issues⟩ := box l
  choose q mem eq using fun i => rig.member (e i).has
  rw [← funext eq]
  have sale := issues r q v mem hv ⊤
  exact ⟨sale.valid rv, sale.upper rv⟩

variable (bulletin : Λ.Bulletin w) (tr : Transcript f Λ w)
include bulletin tr

private lemma booth (a : PressureRoots.Lab.Trial Λ w) (read) :
    ∃ g : Booth a.r.station a.U w.a f Λ.Ω, g.bank = a.b ∧ g.test = a.test ∧ g.read = read := by
  have := a.valid.ci
  obtain ⟨v,seat,relay⟩ := tr a
  have hv : v.Thick := ⟨1, zero_lt_one, .of_forall fun i => (relay.width i).ge⟩
  have h (e : a.I → Λ.Ω) := sold rig box _ _ a.valid.station v hv (seat ∘ e)
  exact ⟨⟨a.b,a.test,read,v,seat,relay,a.valid.station,
    fun c => (bulletin.absolute a read c).1,
    fun e => (h e).choose, fun e => (h e).choose_spec⟩, rfl,rfl,rfl⟩

lemma report (radio : Fleet.Radio.{0} f l)
    (ahead : ∀ q : l.Quake, q.Ahead) {J} (coupon : AllCoupons f l J) : Report w Λ J := by
  constructor
  · intro a R p hp
    have := a.valid.ci
    obtain ⟨g,-,test,rfl⟩ := booth rig box bulletin tr a R
    rw [← test]
    exact g.desk.regular hp
  · intro _ _ _ _ hb
    exact ⟨Bouquet.sheltered hb ahead, Bouquet.sheltered_joint hb ahead⟩
  · intro a R b hb sh
    have := a.valid.ci
    obtain ⟨g,bank,test,rfl⟩ := booth rig box bulletin tr a R
    rw [← test]
    rw [← bank] at sh
    exact g.jets radio hb sh
  intro a R b hb sh hs j small
  have := a.valid.ci
  obtain ⟨g,bank,test,rfl⟩ := booth rig box bulletin tr a R
  rw [← test]
  rw [← bank] at sh
  exact fun {_} => g.initial (coupon tr.single a.valid.station w.nonempty hb hs small) sh

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
