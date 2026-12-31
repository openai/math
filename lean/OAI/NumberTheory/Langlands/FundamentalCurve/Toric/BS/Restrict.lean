module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Spectate

/-!
# Change of active subsystem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {E : Reg R}

namespace BS
open Link

variable (F : BS (C ⊗ᵣ A)) (G : BS (D ⊗ᵣ B)) (e : Link B (E ⊗ᵣ A))

/-- Transfer part of the active register into the spectator. -/
def drop : BS ((D ⊗ᵣ E) ⊗ᵣ A) :=
  G.mv (e.before D ≫ᵢ (assoc ..).symm)

/-- Ignore part of the active register. -/
def rise : BS (C ⊗ᵣ B) :=
  (F.pad E).mv (assoc .. ≫ᵢ e.symm.before _)

lemma apart_adj : (F.rise e).apart G = F.apart (G.drop e) := by
  let link : Link ((C ⊗ᵣ D) ⊗ᵣ B) ((C ⊗ᵣ D ⊗ᵣ E) ⊗ᵣ A) :=
    assoc .. ≫ᵢ (e.before D ≫ᵢ (assoc ..).symm).before C ≫ᵢ (assoc ..).symm
  have hG : (G.widen C).mv link = (G.drop e).widen C := by
    unfold widen drop link
    rw [← mv_before]
    routing
  have hF : ((F.rise e).pad D).mv link = F.pad (D ⊗ᵣ E) := by
    unfold rise link pad
    rw [widen_widen]
    -- e cancellation explicit

    rw [mv_eq]
    unfold widen
    rw [← mv_before, ← mv_before]
    routing
  rw [apart, apart, ← d_mv _ _ link, hG, hF]

lemma zip_zero :
    F.zip (0 : BS (D ⊗ᵣ B)) = (F.rise (braid A B)).pad D := by
  unfold zip rise pad
  rw [← tensor_zero_zero (A := D) (B := B)]
  unfold widen
  rw [← mv_before, ← mv_before, ← mv_before, ← mv_assoc (0 : BS D),
    ← mv_braid F]
  routing


lemma zero_zip :
    (0 : BS (C ⊗ᵣ A)).zip G = (G.rise (refl (A ⊗ᵣ B))).widen C := by
  unfold zip rise pad
  rw [← tensor_zero_zero (A := C) (B := A)]
  unfold widen
  rw [← mv_before, ← mv_before, ← mv_before, ← mv_assoc]
  routing

variable (Z : BS (E ⊗ᵣ A ⊗ᵣ B))

lemma apart_zip_zero : (F.zip (0 : BS (D ⊗ᵣ B))).apart Z = F.apart Z.fst := by
  rw [zip_zero, apart_pad, apart_adj]
  rfl

lemma apart_zero_zip : ((0 : BS (C ⊗ᵣ A)).zip G).apart Z = G.apart Z.snd := by
  rw [zero_zip, apart_widen, apart_adj, drop, snd]
  rw [show (refl (A ⊗ᵣ B)).before E ≫ᵢ (assoc ..).symm = (assoc ..).symm by cable]
end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
