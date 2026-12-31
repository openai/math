module

public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFBasic

/-! Union of opposite cylinders; tensor quotient. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac

variable {C : Ac} [Abel C] [SemTensor C] {X Y : C}

def wall (U : Sb X) (V : Sb Y) : Sb (X ⊗ₒ Y) :=
  (tRight Y).sub U ⊔ (tLeft X).sub V

theorem wall_mono {U U' : Sb X} {V V' : Sb Y} (hu : U ≤ U') (hv : V ≤ V') :
    U.wall V ≤ U'.wall V' :=
  sup_le_sup ((tRight Y).sub_mono hu) ((tLeft X).sub_mono hv)

variable [TensorRightExact C]

theorem wall_sup₂ (U U' : Sb X) (V V' : Sb Y) :
    (U ⊔ U').wall (V ⊔ V') = U.wall V ⊔ U'.wall V' := by
  rw [wall, wall, wall, (tRight_rightExact _).sub_sup, (tLeft_rightExact _).sub_sup]
  ac_rfl

theorem sup_wall (U U' : Sb X) (V : Sb Y) :
    (U ⊔ U').wall V = U.wall V ⊔ U'.wall V := by rw [← wall_sup₂, sup_idem]

theorem wall_sup (U : Sb X) (V V' : Sb Y) :
    U.wall (V ⊔ V') = U.wall V ⊔ U.wall V' := by rw [← wall_sup₂, sup_idem]

theorem wall_proj (U : Sb X) (V : Sb Y) :
    (U.proj ⊗ₐ V.proj).ker = U.wall V := by
  have e : (U.proj ▷ₐ Y).push ((tLeft X).sub V) = (U.quot ◁ₐ V.proj).ker := by
    rw [← top_tensor, push_tensor, Mor.push_top, U.proj_epic.range, Mor.aid_push, top_tensor]
    exact (tLeft_rightExact _).sub_eq_ker_proj V
  rw [← wr_seq_wl, Mor.ker_seq, ← e, Mor.pull_push, wall,
    (tRight_rightExact _).sub_eq_ker_proj U, sup_comm]
  rfl

@[no_expose] def wallQuot (U : Sb X) (V : Sb Y) :
    IsoA (U.wall V).quot (U.quot ⊗ₒ V.quot) :=
  (U.wall V).proj_epic.iso (U.proj_epic.tensor V.proj_epic) (by rw [ker_proj, wall_proj])

end OAI.NumberTheory.Langlands.Sb
