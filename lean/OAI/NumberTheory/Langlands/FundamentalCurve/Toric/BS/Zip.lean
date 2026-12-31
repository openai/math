module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Restrict

/-!
# Cross-spectator concatenation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {J K : Reg R}
open Link

namespace BS

variable (F : BS (C ⊗ᵣ A)) (G : BS (D ⊗ᵣ B))

lemma widen_zip (J K : Reg R) :
    ((F.zip G).widen (J ⊗ᵣ K)).mv ((weave ..).after _) =
      (F.widen J).zip (G.widen K) := by
  unfold zip widen
  rw [← mv_tensor, ← tensor_zero_zero (A := J) (B := K), ← mv_before, ← mv_weave]
  routing

lemma pad_zip (J K : Reg R) :
    ((F.zip G).pad (J ⊗ᵣ K)).mv ((weave ..).after _) =
      (F.pad J).zip (G.pad K) := by
  unfold pad zip widen
  rw [← mv_tensor, ← mv_tensor, ← tensor_zero_zero (A := J) (B := K),
    ← mv_before, ← mv_weave]
  routing

@[simp] lemma mean_widen (J : Reg R) : (F.widen J).mean = F.mean := by
  simp [widen, mean_tensor]

@[simp] lemma mean_pad (J : Reg R) : (F.pad J).mean = F.mean := by simp [pad]

lemma mean_zip : (F.zip G).mean = F.mean + G.mean := by simp [zip, mean_tensor]
lemma sq_zip : (F.zip G).sq = F.sq + G.sq + 2 * (F.mean * G.mean) := by simp [zip, sq_tensor]

lemma apart_sq_zip (F' : BS (J ⊗ᵣ A)) (G' : BS (K ⊗ᵣ B)) :
    (F.zip G).apart (F'.zip G') ^ 2 =
      F.apart F' ^ 2 + G.apart G' ^ 2 +
      2 * ((F.mean - F'.mean) * (G.mean - G'.mean)) := by
  unfold apart
  rw [← d_mv _ _ ((weave C D J K).after _), pad_zip, widen_zip]
  rw [zip, zip, d_mv, d_sq_tensor, mean_pad, mean_widen, mean_pad, mean_widen]

lemma pad_add (F' : BS (C ⊗ᵣ A)) (J : Reg R) :
    (F+F').pad J = F.pad J + F'.pad J := by
  unfold pad widen
  rw [← mv_add, ← mv_add, ← add_tensor, add_zero]

lemma apart_sq_add_le (F' : BS (C ⊗ᵣ A)) (Z : BS (J ⊗ᵣ A))
    (h : (F + F').sq = F.sq + F'.sq) :
    (F+F').apart Z ^ 2 + Z.sq ≤ F.apart Z ^ 2 + F'.apart Z ^ 2 := by
  unfold apart
  simp only [d_sq, sq_pad, sq_widen, h]
  rw [pad_add]
  linarith [add_pair (F.pad J) (F'.pad J) (Z.widen C)]

lemma apart_zip_test (Z : BS (J ⊗ᵣ A ⊗ᵣ B)) (h : F.mean = 0) :
    (F.zip G).apart Z ^ 2 + Z.sq ≤
      F.apart Z.fst ^ 2 + G.apart Z.snd ^ 2 := by
  have e : F.zip G =
      F.zip (0 : BS (D ⊗ᵣ B)) + (0 : BS (C ⊗ᵣ A)).zip G := by
    unfold zip
    rw [← mv_add, ← add_tensor, add_zero, zero_add]
  rw [e]
  refine (apart_sq_add_le _ _ _ ?_).trans_eq ?_
  · rw [← e]
    simp [sq_zip, h]
  · rw [apart_zip_zero, apart_zero_zip]

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
