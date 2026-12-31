module

public import OAI.NumberTheory.Langlands.Law.TwoWays
public import OAI.NumberTheory.Langlands.Law.Binder
public import OAI.NumberTheory.Langlands.NeutralSeed
public import OAI.NumberTheory.Langlands.Serre.AbelClosure
public import OAI.NumberTheory.Langlands.CollageAction

import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.Law.TreeClosure
import OAI.NumberTheory.Langlands.NeutralSeed.SeedClosure
import OAI.NumberTheory.Langlands.LawKernel

/-! P4 Joining in the free collage shape. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law
open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {I I' : Type} {V : UFrame I} {W : UFrame I'}

/-- External law. -/
abbrev external (R : AF C (Step V A)) :=
  observe R (V.rankedDiagT A).toAF

/-- Compatibility of a representation. -/
def CompatibleRep (S : ActionA C A) (R : AF C (Step V A)) :=
  Descends (external R) R ∧ TwoWays S R (V.rankedDiagT A)

/-- The kernel lower bounds from ordinary PP conditions. -/
def ppDeficits (S : ActionA C A) (R : AF C (Step V A)) (R' : AF C (Step W A)) (x : C) :
    Set ℝ :=
  {z | ∃ a, 0 < len A a ∧ ∃ U : Binder (S x a),
    z = ((len _).sb (U.cut R) - (len _).sb (U.cut R')) / len A a}

variable {S : ActionA C A} {U : ActionA B A} {T : ActionA D A}

private theorem upper_iff
    (R : AF C (Step V A)) (R' : AF C (Step W A)) (x : C) (r : ℝ) :
    r ∈ upperBounds (ppDeficits S R R' x) ↔ KernelBound S (external R) (external R') x r := by
  constructor
  · intro h a ha _ _ f g
    unfold external
    rw [observe_ppLen,observe_ppLen,← sub_le_iff_le_add',← div_le_iff₀ ha]
    exact h ⟨a,ha,⟨_,_,f,g⟩,rfl⟩
  · rintro h _ ⟨a,ha,U,rfl⟩
    rw [div_le_iff₀ ha, sub_le_iff_le_add']
    have w := h a ha U.leg U.var
    unfold external at w
    rw [observe_ppLen,observe_ppLen] at w
    exact w

/-- P4 `law:join`. Z is the whole diagram. Its restrictions are the
representatives, and the joining arrows form the natural transformation. -/
theorem joining [QLinear A] [AllLengths A]
    {c : ℝ} (hc : 0 < c) {d₀} (s : NeutralSeed A c d₀)
    (F : ModFun S U) (G : ModFun S T)
    (R : AF B (Step V A)) (R' : AF D (Step W A))
    (h : CompatibleRep U R) (h' : CompatibleRep T R') :
    let J := Collage.cocone F G
    ∃ (K : Type) (H : UFrame K) (Z : AF J.cat (Step H A)),
      CompatibleRep J.action Z ∧
      external (J.left.toAF.seq Z) = external R ∧
      external (J.right.toAF.seq Z) = external R' ∧
      ∀ x, IsLUB (ppDeficits S (F.toAF.seq R) (G.toAF.seq R') x)
        ((len _).sb (Z.map (J.edge x)).ker) := by
  intro J
  have hg : J.Good := Collage.good F G
  clear_value J
  have hs := s.hasSeed hc
  have p : Compatible U (external R) := ⟨step_realizable R,(twoWays_iff ..).mp h.2⟩
  have q : Compatible T (external R') := ⟨step_realizable R',(twoWays_iff ..).mp h'.2⟩
  obtain ⟨M,j⟩ := JoinAPI.join hs (J := J) hg p q
  obtain ⟨_,H,Z,-,d⟩ := j.compatible.realizable.descends hs
  have e : external Z = M := d.observe
  subst M
  refine ⟨_,H,Z,⟨d,(twoWays_iff J.action Z (H.rankedDiagT A)).mpr j.compatible.balanced⟩,j.left,j.right,?_⟩
  intro x
  rw [← observe_nullity Z (H.rankedDiagT A)]
  have w (r) := upper_iff (S := S) (F.toAF.seq R) (G.toAF.seq R') x r
  exact ⟨(w _).mpr ((j.optimal x _).mp le_rfl),
    fun r k => (j.optimal x r).mpr ((w r).mp k)⟩

end OAI.NumberTheory.Langlands.Law

