module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.BoxProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.PatternSight
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.ImprintExtend
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Leak
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Slither
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Drain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.QuillPeel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.GaloisReciprocity.EmitAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.CloseupAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have

/-!
# Closing the leakage and stamping chains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [A.Valid] [A.Unit]

theorem fillLoft (trace : ∀ R : Arith, R.TraceKit)
    [Arith.HaveCanSpec] [HaveDiagActual]
    [Seat.CloseupAPI] [Seat.PeelAPI] [KilnAPI] [EmitAPI]
    [HaveScene] [HaveLevelWave] [WaveTheory.{0}]
    (finish : ∀ (r : Reed A) [r.Valid] [r.DL] [r.Stamped] [r.Leak r] [(drain A).NeBot],
      r.Fledged) : Loft A := by
  have : (drain A).NeBot :=
    drain_neBot _ (fun q => ⟨Backdrop.full q, rfl, inferInstance⟩)
  have (r : Reed A) [r.Valid] : r.Match :=
    by have := trace r.e.R; exact r.match_of_actual
  have (r : Reed A) [r.Valid] : r.DL := dl_of_match _
  have (r : Reed A) [r.Valid] : r.Stamped := stamped_of_match _
  have g (r : Reed A) [r.Valid] (c : Backdrop T) [c.Valid] : r.Gloss c := by
    obtain ⟨P,hp,hk⟩ := KilnAPI.kiln c A
    have V := c.seat_valid A
    have L := Seat.RawAPI.laws V
    have Z := Seat.CloseupAPI.closeup V hp
    have C := Seat.PeelAPI.calculus V hp
    apply gloss_of_marginal _ L.toApertureLaw L.toReadLaw
    exact fun hk' hx =>
      Z.marginal (r.read c hx)
        (fun F => r.sticky_local C F (EmitAPI.peels hk hp) hk')
  have (r s : Reed A) [r.Valid] : r.Spark s :=
    spark_of_gloss _ _ (fun q => ⟨Backdrop.full q,rfl,inferInstance,g r _⟩)
  have (r s : Reed A) [r.Valid] [s.Valid] : r.Leak s := leak ..
  exact {
    valid := inferInstance
    unit := inferInstance
    drain := inferInstance
    dl _ _ := inferInstance
    stamped _ _ _ := inferInstance
    fledged r _ _ := finish r
    leak _ _ _ _ _ := inferInstance
    parity r s _ _ := r.parity s }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
