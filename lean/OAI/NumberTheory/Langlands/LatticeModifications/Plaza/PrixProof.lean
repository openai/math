module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Bargain
import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Proxy

/-!
# Slim chamber pricing through a rich one
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale]
  (W : Palace S) [W.Installed] [Payroll W]
  (r : Reservoir) (c : Census) (D : Daylight S)

variable {W r c D}

theorem prix_of [Solo.Desk W] [BareLaw] [Price.InitialAPI] [Lab.BookLaw] [SealLaw]
    [Palm.ThriftLaw] (pay : Payor W D r c)
    (tour : Solo.Proxy W c) (shop : Overhang W D r c) (hush : Hush W D r) :
    Prix W r c D where
  proxy s outer := s.proxy outer.broad
  receipt s i top far := pay.receipt (i.brief s top) far (i.fit s)
  receipt_proxy _ o pr top far := pay.receipt (o.brief top) far pr.fit
  win_proxy s f o pr thin clear top far h mode :=
    Station.win_proxy pay s f o top h mode shop hush pr thin clear far
  credited_proxy s o pr thin top far _ mode :=
    Station.credited_proxy pay tour s o pr thin top far mode
  win s f i thin clear top far h mode := by
    rw [Station.prix_self tour s i top thin]
    exact Station.win_proxy pay s f (i.outer s) top h mode shop hush
      ⟨i.fit s, le_rfl⟩ thin clear far
  credited s i thin top far _ mode := by
    rw [Station.prix_self tour s i top thin]
    exact Station.credited_proxy pay tour s (i.outer s) ⟨i.fit s, le_rfl⟩ thin top far mode

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
