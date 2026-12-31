module

public import OAI.NumberTheory.Langlands.Separation.SkyDress.Target
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.ULPlan.TensorSub

/-!
# Slot dictionary

The concrete slot append and adjacent swap conventions are exactly
the tensor operations of the ranked ultraproduct.
-/

public section
namespace OAI.NumberTheory.Langlands.Separation.SkyDress.Point

open scoped Ac IsoA
open FlagSky

universe u

variable {A : ℕ → Stage.{u}} {V : UFrame ℕ} {Z : ∀ k, Beam (A k)}
variable (p : Point A V Z)
variable [Serre.Available.{u}]
variable [∀ k, Tensor (A k).C] [∀ k, TensorMeasured (A k).C]

theorem rack_succ (n) : p.rack (n+1) = p.rack n ⊗ₒ p.w := rfl

theorem append_eq {n : ℕ} {S : Sb (p.rack n)} {T : Sb (p.rack (n+1))}
    (h : p.Appends S T) :
    T = S.tensor (⊤ : Sb p.w) := by
  obtain ⟨s,rfl,rfl⟩ := h
  rewrite [← p.plan.sub_top p.w, ← p.plan.sub_tensor]
  rfl

theorem braid_far {n} (t : Turn n) :
    p.braid t.far = p.braid t ⊗ᵢₐ .refl p.w := by
  apply IsoA.ext
  unfold braid
  rw [IsoA.tensor_hom, IsoA.refl_hom]
  simp only [ULPlan.iso, Turn.braid, IsoA.tensor_hom, IsoA.refl_hom]
  rewrite [← p.plan.map_aid p.w, ← p.plan.map_tensor]
  rfl

private theorem map_exchange (X Y : p.plan.cat) :
    p.plan.map ((X ⊗ₒ Y) ⊗ₒ Y) ((X ⊗ₒ Y) ⊗ₒ Y)
        (fun i => (exchange (X.rep i) (Y.rep i)).hom) =
      (exchange X Y).hom := by
  simp only [exchange, IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, IsoA.refl_hom]
  rewrite [← p.plan.map_tAssoc_hom, ← p.plan.map_tBraid_hom, ← p.plan.map_aid X,
    ← p.plan.map_tensor, ← p.plan.map_tAssoc_inv, ← p.plan.map_seq, ← p.plan.map_seq]
  rfl

theorem braid_near (n) :
    p.braid (.near n) = exchange (p.rack n) p.w := by
  apply IsoA.ext
  simp only [braid, ULPlan.iso, Turn.braid]
  exact map_exchange p (p.rack n) p.w

end OAI.NumberTheory.Langlands.Separation.SkyDress.Point
