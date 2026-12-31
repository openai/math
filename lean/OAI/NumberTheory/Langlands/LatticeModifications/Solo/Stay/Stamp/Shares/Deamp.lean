module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.Clip

/-!
# Deamplifying a share

Even when not booked: when a share exists and our rank seat is attained,
the image in the seat can represent the predicate.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp
open ArithmeticIntersections Arith Supply Cuisine.Tide Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  {W : Palace S} {P : Solo.Stay W} {I : Type} {U : UFrame I}
  {m : (P.seat.script.theme I).Records} {z : Buoy I W.bg.N.op}

variable {p : DomainLog P m z} {f : Bank P m z}

theorem Shares.exists_image [P.seat.sys.Attained] (h : Shares P U m z f p) :
    ∃ x, Like U f (image P m z x) := by
  obtain ⟨cs,s,cl,w⟩ := shares_def.mp h
  let x : Rank P m z := fun i => P.seat.sys.clipMore (s i)
  have b := Tendsto.const_mul 2 w.symm
  rw [mul_zero] at b
  refine ⟨x, (witness_image cl x).mp (Like.symm (squeeze_zero (fun _ => dist_nonneg)
    (fun i => ?_) b))⟩
  dsimp only
  rw [explicitImage, ← turn_tape, ← WireSys.Emb.app_lcyl, WireSys.Emb.dist_app]
  exact P.seat.sys.clipMore_le (s i) P.turn (p ⟨i,()⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp
