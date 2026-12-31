module

public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.ActionA.InternalBasic
public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.ActionA.Transform
import OAI.NumberTheory.Langlands.CollageAction
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# A joining in a realizable module category

Consequences of the joining principle and the envelope theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  [Abel B] [Measured B] [Abel D] [Measured D]
  {S : ActionA C A} {T : ActionA B A} {U : ActionA D A}

omit [TensorMeasured A] [Abel A] [Measured A] in
theorem scales_of_pull_law (F : ModFun T U) (h : U.law.pull F = T.law) :
    F.toAF.Scales 1 := by
  refine AF.scales_one_iff_rk.mpr (fun _ _ f => ?_)
  rw [← U.law_rk, ← TLaw.pull_rk, h, T.law_rk]

theorem joint [EnvelopeAPI] (join : JoinPrinciple A)
    (r : T.IsRealizable) (s : U.IsRealizable)
    (F : ModFun S T) (G : ModFun S U) :
    ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E) (V : ActionA E A)
      (i : ModFun T V) (j : ModFun U V) (t : ModTrans (F.seq i) (G.seq j)),
      V.IsRealizable ∧
      (T.Coherent → U.Coherent → V.Coherent) ∧
      i.toAF.Scales 1 ∧ j.toAF.Scales 1 ∧
      ∀ X a,
        (len E).sb (t.app X).ker ≤ a ↔
          KernelBound S (T.law.pull F) (U.law.pull G) X a := by
  obtain ⟨J,good,coh⟩ := Collage.exists_good F G
  obtain ⟨R,h⟩ := join good r.compatible s.compatible
  obtain ⟨E,_,_,V,k,w,c⟩ := h.compatible.envelope
  refine ⟨E, _, _, V, J.left.seq k, J.right.seq k, J.bridge.postBoth k,
    w.realizable, fun t u => c (coh t u),
    scales_of_pull_law _ ((congrArg (·.pull J.left.toAF) w.pull).trans h.left),
    scales_of_pull_law _ ((congrArg (·.pull J.right.toAF) w.pull).trans h.right),
    ?_⟩
  intro X a
  rw [← h.optimal, TLaw.nullity, ← w.mass, ← w.rk, ← (len E).ker_add_rk (k.map (J.edge X)),
      add_sub_cancel_right]
  rfl



theorem iso_of_kernel {E : Ac} [Abel E] [Measured E] {X Y : E} {f : Mor X Y}
    (hlen : len E X = len E Y) (h : (len E).sb f.ker ≤ 0) :
    f.IsIso := by
  have r := (len E).ker_add_rk f
  rw [le_antisymm h ((len E).sb_nonneg _), zero_add] at r
  exact (len_faithful E).isIso_iff.mpr ⟨r, r.trans hlen⟩

theorem joint_iso [EnvelopeAPI] (join : JoinPrinciple A)
    (r : T.IsRealizable) (s : U.IsRealizable)
    (F : ModFun S T) (G : ModFun S U) (h : T.law.pull F.toAF = U.law.pull G.toAF) :
    ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E) (V : ActionA E A)
      (i : ModFun T V) (j : ModFun U V) (t : ModTrans (F.seq i) (G.seq j)),
      V.IsRealizable ∧
      (T.Coherent → U.Coherent → V.Coherent) ∧
      i.toAF.Scales 1 ∧ j.toAF.Scales 1 ∧ ∀ X, (t.app X).IsIso := by
  obtain ⟨E,_,_,V,i,j,t,v,c,a,b,k⟩ := joint join r s F G
  refine ⟨E,_,_,V,i,j,t,v,c,a,b,fun X => iso_of_kernel ?_ ((k X 0).mpr ?_)⟩
  · change len E (i (F X)) = len E (j (G X))
    rw [a.len_eq, b.len_eq, ← T.law_mass, ← U.law_mass, ← TLaw.pull_mass, ← TLaw.pull_mass, h]
  · rw [h]
    intro _ _ _ _ _ _
    rw [zero_mul, add_zero]

end OAI.NumberTheory.Langlands.Law

