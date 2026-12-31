module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol.Optic
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.LagPrisms
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Celluloid
import OAI.NumberTheory.Langlands.StepRegular

/-! Short multiplexing. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol

open ArithmeticGeometry.Langlands

open ArithmeticShtukas.Pulse Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

@[expose]
def strip (b : S.Viol ι) : Celluloid ι S.split where
  Λ := b.Λ
  lo := b.lo
  hi := b.hi
  C := fun u => (b.basis u)⁻¹
  power := b.power

variable {b : S.Viol ι}

lemma strip_valid (hb : b.Step) : b.strip.Valid where
  C_step := hb.1.map Inv.inv
  power_step := hb.2

variable {p : Nat.Primes} {l : S.Scope p} {P : PlaceTower}

lemma Reads.strip_good {t} (hp : S.Pristine p) (h : b.Reads l t) :
    b.strip.Good l.v where
  unram := hp.unram _
  lat := h.integral
  span := h.span
  C u hu := by
    simpa [strip, Same] using And.symm (h.basis u hu)

variable {e : S.E →+* CpUnram p}

lemma strip_frame (hl : l.τ = P.cast S.split l.v) (he : l.Compatible e) (X : P.Lens S.split l.v) (u) :
    b.strip.frame X u = b.frame e u := by
  unfold Celluloid.frame frame
  simp only [Celluloid.strip, strip, optic hl he X, map_inv, inv_inv]

lemma strip_path (hl : l.τ = P.cast S.split l.v) (he : l.Compatible e) (X : P.Lens S.split l.v) :
    b.strip.path X = (b.traj e).M := by
  funext u
  unfold Celluloid.path
  simp only [strip_frame hl he X]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol
