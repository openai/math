module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Kindling
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.EquivBasic
import Mathlib.Algebra.BigOperators.Fin

/-! # Wire pencil for the loss example -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open scoped Ac

variable [HaveDiffuse]
  {C D : Ac.{0}} [Tensor D] [Tensor C] [Abel D] [Measured D] [TensorMeasured D]

private theorem pencil {X Y : D} {t : Mor X X} (ht : t.Diffuse)
    (a b : Mor Y Y) (h : a ≫ₐ b = b ≫ₐ a) (hb : b.IsIso) :
    Mor.IsIso (a ▷ₐ X + b ⊗ₐ t) := by
  suffices hm : (a ▷ₐ X + b ⊗ₐ t).Monic from
    hm.isIso ((len_faithful _).epic_of_rk ((len D).rk_monic hm))
  let s (_ : ℕ) (i : Fin 2) : Mor Y Y := if i = 0 then a else b
  have hj j : JointMono (s j) := by
    intro x hx
    apply hb.monic
    simpa [s] using hx 1
  have hm := pencil_monic ht (fun _ => Y) s hj (by
    intros
    unfold s
    split <;> split <;> first | rfl | exact h | exact h.symm)
  rw [Fin.sum_univ_two] at hm
  simp [s] at hm
  exact hm

private theorem pencil_pull (F : TFun C D) (hf : F.toAF.Full) (hr : F.toAF.Faithful)
    {X Y : C} {t : Mor X X} (ht : t.Diffuse) (a b : Mor Y Y)
    (h : a ≫ₐ b = b ≫ₐ a) (hb : ∃ e : IsoA Y Y, e.hom = b) :
    ∃ e : IsoA _ _, e.hom = a ▷ₐ X + b ⊗ₐ t := by
  have d : (F.map t).Diffuse := by
    have g := F.map_isIso ht
    rw [AF.map_sub] at g
    have i := (F.mul X X).hom_isIso
    have m := i.seq g
    rw [Mor.seq_sub, ← F.mul_nat, ← F.mul_nat, ← Mor.sub_seq, AF.map_aid] at m
    exact m.of_seq_left i
  have g : (F.map b).IsIso := by
    obtain ⟨e, he⟩ := hb
    exact he ▸ F.map_isIso e.hom_isIso
  have P := pencil d (F.map a) (F.map b) (by rw [← AF.map_seq, ← AF.map_seq, h]) g
  have i := (F.mul Y X).hom_isIso
  have m : (F.map (a ▷ₐ X + b ⊗ₐ t)).IsIso := by
    apply Mor.IsIso.of_seq_right _ i
    rw [AF.map_add, Mor.seq_add, ← F.mul_nat, ← F.mul_nat, ← Mor.add_seq, AF.map_aid]
    exact P.seq i
  exact ⟨hf.preimageIso hr m.iso, hr (hf.map_preimageIso_hom hr m.iso)⟩

theorem Tower.Level.loss_pencil {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K] (L : T.Level) [L.Supply] :
    Wires.Denoms.Pencil L.wires := by
  obtain ⟨X, hx, t, ht, clear⟩ := L.diffuse_wire
  exact ⟨X, t, hx.symm ▸ zero_lt_one, clear,
    pencil_pull B.R.ngT B.R.full_ng B.R.faithful_ng ht⟩
