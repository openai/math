module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Tilt

/-!
# Tilt equality for a linear equivalence and a single chart on each side
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WTProgram

open AG Ordnance
variable {R : Roster} {S T : Shape R} [BM (Space R.k)] [WTProgram R]
    {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {dA : Dial S σ} {dB : Dial T τ}
    {i : R.I} {j : ℕ} {eA : (S.profile i).Aux → ℕ} {eB : (T.profile i).Aux → ℕ}
    {f : Chord (B.usingLabels A.D) τ A σ}

lemma Tilt.scale
    {q : ℚ} {L : MarkCH A.D.wtRep (S.profile i).word ≃ₗ[ℂ] MarkCH A.D.wtRep (T.profile i).word}
    (h : Tilt A B dA dB i j eA eB (A.alcove dA) f .id (.scale q) L.symm.toLinearMap)
    {μ ν a}
    (t : ((B.usingLabels A.D).alcove dB).Trusted μ)
    (u : (A.alcove dA).Trusted ν)
    (up : ((B.usingLabels A.D).alcove dB).FromBelow (A.alcove dA) f.call f.width a μ ν)
    (z) :
    a * run (B.usingLabels A.D) dB i j eB μ (L z) = q * run A dA i j eA ν z := by
  rw [h t u (Interval.listener u (by simp)) up u.selfBelow]
  rw [Interval.ratio,mul_one,LinearEquiv.coe_coe,L.symm_apply_apply]

end WTProgram
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
