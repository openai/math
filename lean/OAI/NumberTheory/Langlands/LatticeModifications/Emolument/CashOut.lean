module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Cashing payroll on sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open CategoryTheory.Langlands

open _root_.Filter


section

open _root_.CategoryTheory DG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.Topology PIT Teller Wall Euler
open scoped CoeffNorm

variable {I : Type} {M : Machine I} {D : Type} [AddCommGroup D]
  {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {b : Berth M D Q}
  {A : Scene (orthant σ)} {i : A.seed.Map b.B.seeds}
  {Y : Mint b.B.reader.heart}
  {a : b.B.test.Feasible Y.metal.C} {m : Seal.Mode} {n : ℕ}
  (pay : Paycheck b i Y a m n)
  (X : (A.sec m).C.Obj)
include pay

lemma Paycheck.film {s} (e : Q.dir.Eligible s) :
    (b.logOver i Y a).film m n X s = (b.passbook A i).film m n X s := by
  unfold Scene.Passbook.film
  congr 1
  funext l
  exact congrFun (pay.reprints.same (e.scaleGloss pay.reprints.valid.valid.register.direction l)) X

lemma Paycheck.pull {f v} (p : Pinned b i Y a m f) (rep : Of (b.logOver i Y a) m f X v) :
    (b.logOver i Y a).Pull m X v.1 :=
  ⟨_, (pay.pinned f).mp p, v,rfl,rep⟩

lemma Paycheck.booth (ready : A.Ready) (staff : (A.sec m).Staffed) :
    (b.logOver i Y a).Booth m n where
  toValid := pay.reprints.valid
  ready := ready
  staffed := staff
  soldAt := pay.reprints.sold

theorem Paycheck.cashOut [BookLaw] [SealLaw]
    (ready : A.Ready) (staff : (A.sec m).Staffed)
    {s} (e : Q.dir.Eligible s)
    {v} (pull : (b.logOver i Y a).Pull m X v)
    {g : ℕ → _} (wages : ∀ j, Stipend b Y s (v j) (g j)) :
    Tendsto (fun j => Film.watch Q.dir.old (g j)) UFrame.omega.f
      (𝓝 ((b.passbook A i).film m n X s)) := by
  rw [← pay.film X e]
  apply ((pay.booth ready staff).collapse pull e).congr
  intro j
  exact congrArg _ ((pay.audited.formula e.sound _ _).mp (wages j))

end

open PIT Author Supply Custodian Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Ac

class ReceiptLaw : Prop extends ActLaw where
  receipts
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b : Album x U} {a : b.Snap}
    [Serre.Available.{0}]
    [LocalCore C] [SemTensor C] [TailTensor C]
    {patch : Legend.Patch l} {z : a.Photo} {X : z.B.A.Rig} :
    Qualified patch z X → Receipted patch z X

theorem issueReceipts [ActLaw] [DayLaw] [BookLaw] [SealLaw] [MintLaw] [Teller.ImprintLaw] :
    ReceiptLaw where
  receipts h :=
    let k := ActLaw.activate h
    let t := k.fits.age.choose_spec
    k.receipts_of (t.lights .direct).ready (fun m => (t.lights m).staffed)

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
