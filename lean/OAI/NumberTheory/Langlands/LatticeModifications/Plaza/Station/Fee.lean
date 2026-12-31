module

public import OAI.NumberTheory.Langlands.LatticeModifications.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Deal

/-!
# Aligning fees in the game
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

open ArithmeticIntersections Arith Supply Solo

set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}
  (H : Station W U) (c : Seal.Mode) (C : Worth.Patch S)

lemma fee_peak (w : PIT.Qty) :
    H.fee w = (H.table c C).rates.peak ((H.table c C).w w) := by
  let L := (H.θ.dial 1).patch H.t w
  have eq : L.polar = S.clock.polar (fun i : L.face => L.color i) (fun i => L.width i) := by
    funext j
    exact (L.face.sum_attach (fun i => L.width i * S.clock.len (L.color i) j)).symm
  change S.clock.contact L.w (S.clock.signed (S.clock.span L.polar)) (1:ℚ) / H.P.vol^2 = _
  rw [div_eq_mul_inv, mul_comm, ← inv_pow, eq, Rat.cast_one]
  rfl

variable [DG.Db.Law] {c} {e : H.spool}

lemma deal_pair (x : H.X c e) (y : H.Y c e) :
    H.dealAt C.area y x = (H.table c C).pair x y := by
  unfold dealAt
  simp_rw [fee_peak H c C]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
