module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wheel.Season
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift.Static
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shift.Pull
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

/-!
# Transferring low fees via near-invariance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {ι : Type} {W Q Z : Reg R} {v : R.Place} {T : ℝ}

namespace Shift
open Link BS
variable (d : Shift ι A W)
variable {d} {g : On A Q} {F : BS (B ⊗ᵣ A)}

omit [NeutralTensor R] in
private lemma four (F G H K : BS A) :
    (F+H).d₁ (G+K) ≤ F.d G + K.d₁ H := by
  refine (d₁_triangle _ (G + H) _).trans (add_le_add ((d₁_add ..).trans (d₁_le ..)) ?_)
  rw [add_comm G, add_comm G, d₁_comm]
  exact d₁_add ..

private def e0 (F : BS (B ⊗ᵣ A)) (Q : Reg R) :=
  (ending (refl (A ⊗ᵣ Q))).see F

private lemma double (F : BS (B ⊗ᵣ A)) (Q W : Reg R) :
    (e0 (e0 F Q) W).mv ((assoc ..).before B) =
      (F ⊗ₛ (0 : BS (Q ⊗ᵣ W))).mv (assoc ..) := by
  unfold e0
  simp only [Shot.see, ending, ← mv_after]
  rw [← tensor_zero_zero (A := Q) (B := W), ← mv_assoc]
  routing

private lemma overlap (s : d.Static F) (L : BS A) (i : ι)
    (x : (Q ⊗ᵣ W).Cut) {ε : ℝ}
    (h : ((((d.pull g).shot i).view (L ⊗ₛ 0)).mv (assoc ..)).d₁
      (L ⊗ₛ ind x) ≤ ε) :
    (((F + (0 ⊗ₛ L)) ⊗ₛ ind x).mv (assoc ..)).d₁
      ((((d.pull g).shot i).see
        ((ending g).see F + (0 ⊗ₛ L ⊗ₛ 0))).mv ((assoc ..).before B)) ≤
      (e0 F Q).d ((ending g).see F) + ε := by
  have j : ((F + (0 ⊗ₛ L)) ⊗ₛ ind x).mv (assoc ..) =
      (e0 (e0 F Q) W).mv ((assoc ..).before B) + (0 ⊗ₛ L ⊗ₛ ind x) := by
    rw [double, ← mv_assoc 0 L, ← mv_add, ← add_tensor, zero_add]
  rw [j, see_add, s.pull g, Shot.tensor_see, mv_add, mv_before]
  refine (four ..).trans ?_
  rw [d_mv, d₁_zero_tensor, e0, Shot.d_see]
  exact add_le_add le_rfl h

variable [Fintype ι] [Nonempty ι] [Excess R] [v.canSpec.Good] {w : Wheel ι Z}

lemma Witness.transfer (k : w.Season v T)
    {target : ι → (Q ⊗ᵣ W).Cut} {ε : ℝ}
    (wit : d.Witness g target ε)
    (f : F.Free) (m : F.mean = 0) (s : d.Static F) :
    w.cost v T (fun i => ind (target i)) ≤
      d.fee w v T F +
        (((ending (refl _)).see F).d ((ending g).see F) + ε) := by
  obtain ⟨L,l,z,h,b⟩ := wit
  have a := k.lip (fun i => overlap s L i (target i) (b i))
  rw [k.mv, k.mv] at a
  have u : ((ending g).see F).Free := (f.tensor free_zero).mv _
  have t := (d.pull g).fee_add k u (free_zero.tensor (l.tensor free_zero))
    ((d.pull g).static_noise h B)
  rw [fee_pull g k] at t
  have mm : (F + (0 ⊗ₛ L)).mean = 0 := by simp [mean_add, mean_tensor, m, z]
  exact (k.remove mm target).trans (a.trans (add_le_add t le_rfl))

end Shift
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
