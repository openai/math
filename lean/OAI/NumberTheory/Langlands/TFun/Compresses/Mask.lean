module

public import OAI.NumberTheory.Langlands.TransverseStable
public import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.AFBasic

/-! # Mask: any cut after wire battery is range of an idempotent -/

public section

namespace OAI.NumberTheory.Langlands.TFun.Compresses

open scoped Ac
open Filter

variable {N K : Ac.{0}} [Tensor N] [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
  {j : TFun N K} {r : N → ℝ}

private theorem idem_aux {C : Ac} [Abel C] {X Y Z : C} (f : Mor X Y) (e : IsoA Y Z)
    (hs : ∃ s, f ≫ₐ s = aid X) :
    ∃ g : Mor Z Z, g ≫ₐ g = g ∧ g.range = e.hom.push f.range := by
  obtain ⟨s,hs⟩ := hs
  refine ⟨e.inv ≫ₐ s ≫ₐ f ≫ₐ e.hom, ?_, ?_⟩
  · simp only [Mor.seq_assoc,IsoA.hom_inv_seq]
    rw [← Mor.seq_assoc f,hs,Mor.aid_seq]
  · have : (e.inv ≫ₐ s).Epic :=
      e.inv_epic.seq (.of_seq (f := f) (hs.symm ▸ (Mor.IsIso.aid _).epic))
    rw [← Mor.seq_assoc,this.range_seq,Mor.range_seq]

theorem mask (h : j.Compresses r) {X} (p : j.wireSys.pred X) :
    ∀ᶠ Y in batteryFilter r, ∃ g : Mor (j (X ⊗ₒ Y)) (j (X ⊗ₒ Y)),
      g ≫ₐ g = g ∧ g.range = j.wireSys.ten.cyl Y p := by
  let q : Sb (j X) := p
  refine (h.mono (j.covered X) q.incl_monic).mono fun Y hy => ?_
  exact idem_aux _ (j.mul X Y) hy

theorem mask_some (h : j.Compresses r) {X} (p : j.wireSys.pred X) :
    ∃ Y, r Y = 1 ∧ ∃ g : Mor (j (X ⊗ₒ Y)) (j (X ⊗ₒ Y)),
      g ≫ₐ g = g ∧ g.range = j.wireSys.ten.cyl Y p := by
  have := h.neBot
  exact ((batteryFilter.mass _).and (h.mask p)).exists

end OAI.NumberTheory.Langlands.TFun.Compresses
