module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Earn
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Wind
public import OAI.NumberTheory.Langlands.StorageBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι} {B : Kite.Provider M}
variable [AddCommGroup D] {p q r : Sheet M.N D}
variable [Serre.Available.{0}] {k l : Bool} {f : MX M p.box q.box}


omit [Serre.Available] [AddCommGroup D] in
lemma spread (s : Station I) {a b} (g : MX M a b) :
    ∃ r t : Region M, BankZone s.U r ∧ g.Uses s.U t ∧ ∀ᶠ i in s.U.f, Disjoint (r i) (t i) := by
  obtain ⟨t,n,v⟩ := MX.tiny (U := s.U) g
  exact ⟨(fun i => ⊤ \ t i),t,.of_forall (fun i => (M.bench i).S.bank_top.sdiff (n i)),
    v,.of_forall fun _ => by simp [disjoint_iff]⟩

variable {x : Context M D}

structure Feed (s : Station I) (x : Context M D) (p : Sheet M.N D) : Prop where
  ok : x.OK s
  free : FreeParcel s p
  uses : x.Use s p.box.use

namespace Feed
variable (a : Feed s x p)
include a
omit [Serre.Available]

lemma join : FreeParcel s (x.pre*p) := a.ok.parcel.mul a.free a.uses.1

lemma fits : x.stamp.Fits s (x.pre*p).box :=
  (a.ok.before.union a.uses.2).mono (a.ok.parcel.clean.use_mul a.free.clean)

lemma heard : Sound s (x.stamp.sheet D*(x.pre*p)) :=
  ⟨_,a.ok.stamp.scaled.mul a.join a.fits⟩

lemma heard' : Sound s (x.sheet*p) := dressed a.free a.ok a.uses

end Feed

namespace Firm
variable (v : Firm s o h B)
include v

lemma press (a : Feed s x p) (b : Feed s x q)
    (f : MX M p.box q.box) (k : Bool) :
    Bill s o h p q k f x ↔ Wage s o h (x.stamp.sheet D*(x.pre*p)) (x.stamp.sheet D*(x.pre*q))
      k ((f.wl x.pre.box).wl x.stamp.batch) :=
  v.bend a.heard' b.heard' a.heard b.heard

lemma restamp {n : Stamp M}
    (z : Stamp.Balanced s x.stamp n)
    (a : Feed s x p) (b : Feed s x q)
    (a' : Feed s ⟨n,x.pre⟩ p) (b' : Feed s ⟨n,x.pre⟩ q) :
    Bill s o h p q k f x ↔ Bill s o h p q k f ⟨n,x.pre⟩ := by
  obtain ⟨r,t,g,u,d⟩ := spread s (f.wl x.pre.box)
  rw [v.press a b, v.press a' b']
  exact v.kite_swap z g u d a.join b.join a.fits b.fits a'.fits b'.fits

end Firm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
