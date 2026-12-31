module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.SuitableInk
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.VoucherAPI.Voucher
public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Seated.DuskSeated
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus.Recording
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Concerto

/-!
# Disk recital at the spot

Single donor recital; shared by Dusk (any setup) and P5.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk

open CategoryTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun]

private theorem atSite {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LocalCore C] [SemTensor C] [TailTensor C]
    (A : Vestibule S) (p : Nat.Primes) [(A.B.prime p).Central]
    (s : SkySample (A.B.prime p) C)
    (e) (h : s.e = e) : ∃ x : A.Spot p e C, x.sample = s := by
  subst e
  exact ⟨⟨s.F, s.h, s.k⟩, rfl⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Festival.VoucherAPI] [Concerto]
variable (W : Vestibule S) [W.B.Valid]
variable (T : Tower W.B) [T.Valid] [SecondCountableTopology T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] [StarTensor C] [WindowTensor C]

variable [T.ProductLaws] [T.SecantLaws] [RankQuotients.{0}]

theorem recital (pass : W.f.Headliner) (m : Marking W.B) (suit : W.f.SuitableInk m)
    (d : Donor T.K) [(W.B.prime d.p).Central]
    {s : SkySample (W.B.prime d.p) C} {V : TFun W.B.R.N (FB C)} {v}
    (att : (V.seq (genT C)).wireSys.Attained)
    (act : s.Actual) (site : s.e = d.eval) (cast : s.projection = V)
    (sings : W.f.soloist s = W.vocalist d.p d.eval (V := V) v) :
    ∃ g : Take d V,
      Bravo d W.f V g.still g.cantata g.mixer d.eval v ∧
      v.Playbill (W.f.choir d.eval) g.mixer ∧ v.Runs (W.f.choir d.eval) ∧
      g.mixer = (s.tour m).mixer ∧
      Seated W T d s V v g := by
  obtain ⟨x, rfl⟩ := atSite W d.p s d.eval site
  subst V
  have eq : W.f.lift.vocal x.sample = v := by
    unfold Vestibule.vocalist Festival.soloist at sings
    injection sings
  subst v
  have := pass.lift
  have := W.f.lift.blue
  obtain ⟨_, _, _, ws, dg, ar, km, hm, sound, joint, hj⟩ := suit
  obtain ⟨valid, motions, runs, playbill⟩ :=
    Festival.VoucherAPI.issue W.f x.sample (pass.screen.reg (Set.mem_univ _)) ar hm sound joint hj
  obtain ⟨t, a, portrait, bravo⟩ := Concerto.play d W.f x.sample m ws dg km
    (pass.ready _) pass.slot act rfl valid @motions
  have concert : Bandstand.Concert T W.f d x.sample t a :=
    ⟨act, rfl, bravo.chorus, portrait, _, playbill.hosts, bravo.mixer, bravo.refrain⟩
  choose r hr using fun L h => bravo.chorus.recording (L := L) h
  exact ⟨⟨t, a, _, r, hr⟩, bravo, playbill, runs, rfl, .mk x _ concert⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
