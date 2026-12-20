module

public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Direct.Warp
public import OAI.NumberTheory.ShaFiniteness.Tape.Spec

/-!
# Eligible operators give automorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA Op Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

variable {safe : Subgroup Gate}

section

variable {S : NSA.Obj.{0}} [HIdx S] {K : Type} [Field K]
  {n : ℕˢ} {C : Stage} {V : C.Obj}
  {act : Op S K Gate → (V ⟶ₒ V)} {f : Op S K Gate}

lemma TwoWay.bijective (hf : TwoWay n f) (h : SpecAction n act) :
    Bijective (act f) := by
  refine Hom.bijective_of_comp (g := act (Ring.inverse f)) ?_ ?_
  · show _ * act f = 1
    rw [← h.mul hf.2.2 hf.2.1, Ring.inverse_mul_cancel _ hf.1, h.one]
  · show act f * _ = 1
    rw [← h.mul hf.2.1 hf.2.2, Ring.mul_inverse_cancel _ hf.1, h.one]

lemma Eligible.bijective [Nonempty S] [NumberField K] [Fits S n] [C.Strict]
    (hf : Eligible n safe f) (h : SpecRank n act) : Bijective (act f) := by
  obtain ⟨L,M,R,hL,hR,hM,hP,hU,rfl⟩ := hf.factor
  rw [h.mul (hL.2.1.mul hM) hR.2.1, h.mul hL.2.1 hM]
  exact ((hL.bijective h.1).comp (h.bijective hM hP hU)).comp (hR.bijective h.1)

end

variable {D : Script} {S : Square D} {f : D.R}

lemma Eligible.act (hf : Eligible D.n safe f) (t : Tape S) [t.Register] :
    Bijective (t.act f) :=
  hf.bijective t.specRank

end OAI.NumberTheory.ShaFiniteness.Jets
