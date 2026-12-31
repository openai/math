module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Positive
public import OAI.NumberTheory.Langlands.DG.Presented

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
Evaluating enhanced functors on a resolving packet domain.
-/

namespace Test

variable {ι : Type} (S : Test ι)

/-- Generators on a packet domain. -/
@[instance_reducible]
def genOn (p : S.Packet → Prop) : FullDom p ⥤ S.T.Obj :=
  FullDom.inc p ⋙ S.gen

instance (p) : (S.genOn p).Additive := by unfold genOn; infer_instance

theorem ι_qOn (p) : cpx.ι _ ⋙ (S.qOn p).h = S.genOn p := by
  rw [genOn,← S.embedOn_h,embedOn,DGCat.Obj.comp_h,Strict.enh_h]
  rfl

variable (D : DGCat) [Stable D]

theorem presented [MoritaLaw] : Presented S.T D S.gen S.rel :=
  Presented.of_quotient _ S.q (S.pre_q D) (S.Tw.quotient_kills S.rel) S.desc

theorem presented_null [RoofLaw] : Presented S.T D S.gen S.null :=
  Presented.of_quotient _ S.q (S.pre_q D) (fun _ => S.null_iff.mp)
    (fun P k => S.desc P (fun X h => k X (S.null_of_rel h)))

variable {S} {p : S.Packet → Prop}

/-- Extension and comparison principle. -/
theorem ResolvesOn.presented [RoofLaw] (h : S.ResolvesOn p) :
    Presented S.T D (S.genOn p) (S.nullOn p) := by
  rw [← ι_qOn]
  exact Presented.of_quotient _ _ (h.pre_qOn D) (fun _ => (S.nullOn_iff p).mp) h.desc

end Test
end OAI.NumberTheory.Langlands.LatticeModifications
