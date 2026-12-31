module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GLiftMarkers
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe
public import OAI.NumberTheory.Langlands.EN.CapDefs
public import OAI.NumberTheory.Langlands.Row.RowTest
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.EN.CapAlg

/-!
# Row braid for graph markers

The gate with input registers in order E × D. In these coordinates
the marker depends on E only and the seat on D only.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith EN

variable {R : Arith} [HaveSys] [R.Coherent]
    {N : Sky finiteKit R} (G : GLift N)
    (D E : ALab finiteKit) (a : D →+ E)

def pass :
    (G.row 1 E.lab * G.row 1 D.lab).Iso (G.row 1 (D.prod E).lab) :=
  (Row.Iso.mulComm _ _).trans <| ((G.regs 1).mulIso D.lab E.lab).trans
    ((G.regs 1).iso (shear (A := D.lab) E ⟨a,trivial⟩).symm)

def braid (X : Row R.B) :
    (X * G.row 1 E.lab * G.row 1 D.lab).Iso (X * G.row 1 (D.prod E).lab) :=
  (Row.Iso.mulAssoc _ _ _).trans ((Row.Iso.refl X).mul (pass G D E a))

variable {H : Geo finiteKit} (L : LMS R.B)
    (P : Print H L (G.regs 1).toSGFun 1)

lemma pass_act (v : State H E.lab) (q : State H D.lab) :
    L.act (pass G D E a) (L.mul (P v) (P q)) =
      P (push (shear (A := D.lab) E ⟨a,trivial⟩).symm (q ⊗ₑ v)) := by
  rw [pass,L.act_trans,L.act_mulComm,L.act_trans,P.map_push,P.map_tens]

lemma pass_anchor (t) :
    L.act (pass G D E a) (L.mul (P (anchor H E.lab t)) 0) =
      P (readLine H (graph D E a) t) := by
  rw [← P.map_zero,pass_act,graph,readLine_pull,readLine_snd]

lemma pass_marker :
    let u := (Real.sqrt (Real.log (Nat.card E)))⁻¹
    let y := (G.gen 1) (anchor N.gen E.lab u)
    ((G.row 1 (D.prod E).lab).toScore
        (R.generic.act (pass G D E a) (R.generic.mul y 0))) =
      (markers G).mark (graph D E a) := by
  dsimp only
  rw [pass_anchor]
  rfl

lemma pass_low [Control H] (q : State H D.lab) (h : Low D (.id _) q 0) :
    L.act (pass G D E a) (L.mul 0 (P q)) =
      P (q ⊗ₑ (0 : State H E.lab)) := by
  have hh := (h.all E ⟨a,trivial⟩).emit
  rw [Emit,anchor_zero] at hh
  rw [← P.map_zero,pass_act]
  congr 1
  exact (congrArg (push _) hh).symm.trans (push_symm_push ..)

lemma braid_act {X} (x : L X) (v) (q) :
    L.act (braid G D E a X) (L.mul (L.mul x v) q) =
      L.mul x (L.act (pass G D E a) (L.mul v q)) := by
  rw [braid,L.act_trans,L.act_mulAssoc,L.act_mul,L.act_refl]

lemma braid_cylinder (X : Row R.B)
    {ι : Type*} (u : ι → X.bdl.Cut) (t : ι → ℝ) :
    ∃ w,
      (⨆ i, (u i).tensor (((markers G).mark (graph D E a)).ge (t i))) =
        (braid G D E a X).bdlGen.sub
          (((X * G.row 1 E.lab).axes (G.row 1 D.lab)).left w) := by
  have he := Row.rebraid_iSup (braid G D E a X)
    (fun y => R.generic.act (pass G D E a) (R.generic.mul y 0))
    (by simp) (fun x y => braid_act ..) u
    ((G.gen 1) (anchor N.gen E.lab (Real.sqrt (Real.log (Nat.card E)))⁻¹)) t
  simp_rw [Row.test,pass_marker G D E a] at he
  obtain ⟨w,hw⟩ := he
  exact ⟨w,(iSup_congr fun _ => (Sb.rect_eq_tensor ..).symm).trans hw⟩

lemma braid_zero [Control H] (X : Row R.B) (q : State H D.lab) (h : Low D (.id _) q 0) :
    L.act (braid G D E a X) (L.mul 0 (P q)) =
      L.mul 0 (P (q ⊗ₑ (0 : State H E.lab))) := by
  rw [← L.mul_zero_zero X (G.row 1 E.lab),braid_act,pass_low _ _ _ _ _ _ _ h]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
