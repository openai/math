module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SurTug
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer.Good.MixerOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSTrim

/-!
# Throbbing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

namespace Dial
variable (d : Dial T G U W) (F K : BS W) (p : Leaf T A X) (t : A → G)

lemma throb_pitch :
    d.throb F p t = 2 * d.pitch F p t 0 := by
  rw [throb, d₁_call, pitch]
  simp only [BS.call, addConst_zero, tug, mean_mv]
  rw [sup_comm _ (_ ⊗ₛ F)]
  ring

lemma throb_pad (q : Leaf T B Y) :
    (d.pad q).throb (0 ⊗ₛ F) p t = d.throb F p t := by
  rw [throb_pitch,pitch_pad,throb_pitch]

lemma throb_le :
    d.throb F p t ≤ d.throb K p t + 2 * (F.d₁ K) := by
  rw [← d₁_tensor F K (0 : BS X)]
  exact movement_le ..
end Dial

namespace Mixer.Good
variable {ι : Type} [Fintype ι] {π : ι → R.Place} {M : Mixer π}
variable (h : M.Good) (d : Dial T G U W) (p : Leaf T A X) (t : A → G)
include h

lemma slide (f : ι → BS W) :
    M.put (fun j => d.slide (f j) p t) = d.slide (M.put f) p t := by
  unfold Dial.slide Dial.tug
  rw [h.mv,h.tensor _ _ free_zero]

lemma mean_zero {f : ι → BS W} (hf : ∀ j, (f j).mean = 0) :
    (M.put f).mean = 0 := by
  simp [h.mean,hf]

lemma air {f : ι → BS W} {ε} {i : Ink T} [i.Good]
    (hf : ∀ j, d.Stopped i (f j) ε) :
    d.Air (M.put f) i ε := by
  intro B C _ _ _ _ Y q g hg t l Q
  have hq : Q.Free := (i.clean_scan ..).free
  rw [Dial.tug, ← h.tensor _ _ hq, ← h.mv]
  exact h.d₁_le (fun j => (BS.d₁_le ..).trans (hf j q hg t Q))

lemma throb_kept {f : ι → BS W} (q : Leaf T B Y)
    {g : ι → BS (Y ⊗ᵣ W)} {b}
    (k : ∀ j, d.Kept (f j) q (g j) b) :
    d.throb (M.put f) p t ≤ (d.pad q).throb (M.put g) p t + 2 * b := by
  rw [← Dial.throb_pad d _ _ _ q]
  refine ((d.pad q).throb_le ..).trans (add_le_add le_rfl (by
    rw [d₁_comm, ← h.tensor _ _ free_zero]
    gcongr
    exact h.d₁_le (fun j => (BS.d₁_le ..).trans (k j).close)))
end Mixer.Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
