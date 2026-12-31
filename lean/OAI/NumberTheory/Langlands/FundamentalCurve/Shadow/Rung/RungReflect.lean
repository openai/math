module

public import OAI.NumberTheory.Langlands.LWireBasic
public import OAI.NumberTheory.Langlands.WireSys.AttainedSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormScales
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Reflecting wire rationality from a spectator amplification
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith}

public theorem pole_wr [FormScales R] (A B C : R.Bundle) (f : Mor A.gen B.gen) :
    (A.tensor C).form.pole (B.tensor C).form (f ▷ₐ C.gen) =
      ENNReal.ofReal C.rank * A.form.pole B.form f := by
  rw [← Bundle.tensor_form, ← Bundle.tensor_form]
  exact FormScales.right ..

public theorem rat_wr [FormScales R] (A B C : R.Bundle) (f : Mor A.gen B.gen)
    (hc : 0 < C.rank) :
    (A.tensor C).Rat (B.tensor C) (f ▷ₐ C.gen) ↔ A.Rat B f := by
  rw [← Bundle.pole_lt_top,← Bundle.pole_lt_top,pole_wr,ENNReal.mul_lt_top_iff]
  simp [(ENNReal.ofReal_pos.mpr hc).ne']
  intro h
  simp [h]

private theorem distrib (A B C : R.Bundle) :
    ((A.bip B).tensor C).Integral ((A.tensor C).bip (B.tensor C))
      ((tRight C.gen).bipIso _ _).hom :=
  ⟨bip.lift (bip.fst ▷ₐ _) (bip.snd ▷ₐ _),
    by rw [Bundle.map_lift,Bundle.map_tensor,Bundle.map_tensor,Bundle.map_fst,
      Bundle.map_snd,Bundle.map_aid]; rfl⟩

variable [R.NeutralTensor] (U : R.wires.Sub)

private theorem pre {X Y : R.N}
    {f : Mor (R.ofN X).gen (R.ofN Y).gen}
    (h : (R.ofN X).Integral (R.ofN Y) f)
    {p : Sb (R.ofN Y).gen} (hp : U.mem (X := Y) p) :
    U.mem (X := X) (f.pull p) := by
  obtain ⟨i,rfl⟩ := h
  exact U.pre (show Mor X Y from i) hp

private theorem cyl_back [U.sys.Attained] {X} {p : R.wires.pred X} (Y : R.N)
    (hy : 0 < (R.ofN Y).rank) (h : U.mem (R.wires.ten.cyl Y p)) : U.mem p := by
  have k : 0 < R.wires.mass Y := by
    change 0 < (len _).sb (⊤ : Sb (R.ofN Y).gen)
    rw [Length.sb_top]
    exact hy
  apply U.attainClosed_of_attained
  exact fun _ he => ⟨Y,_,k,h,by rw [dist_self]; exact mul_pos he k⟩

public theorem reflect_mem [U.sys.Attained] {X Y : R.N}
    (f : Mor (R.ofN X).gen (R.ofN Y).gen)
    (Z : R.N) (hz : 0 < (R.ofN Z).rank)
    (h : U.mem (X := bip (X ⊗ₒ Z) (Y ⊗ₒ Z)) (f ▷ₐ (R.ofN Z).gen).graph) :
    U.mem (X := bip X Y) f.graph := by
  apply cyl_back U Z hz
  rw [R.wires_cyl]
  have p := pre U (X := bip X Y ⊗ₒ Z) (distrib ..) h
  erw [← (tRight (R.ofN Z).gen).sub_graph f,(IsoA.hom_monic _).pull_push] at p
  exact p


public theorem reflect {B : Base} [B.R.NeutralTensor] [FormScales B.R] {T : Tower B}
    (L : T.Level) [L.D.sub.sys.Attained] [ResolutionAPI false]
    {X Y : B.R.NG} (f : Mor X Y) (Z : B.R.NG) (hz : 0 < (B.R.ofNG Z).rank)
    (h : L.WireRat (f ▷ₐ Z)) : L.WireRat f := by
  rw [L.wireRat_iff] at *
  exact ⟨(rat_wr _ _ _ _ hz).mp h.1, reflect_mem L.D.sub _ Z hz h.2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
