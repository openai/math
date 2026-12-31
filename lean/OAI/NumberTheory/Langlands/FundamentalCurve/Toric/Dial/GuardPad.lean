module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.Lever

/-!
# Guard cabling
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
variable (d : Dial T G U W)
variable (p : Leaf T A X) (q : Leaf T B Y) (r : Leaf T C Z)

omit [Coherent R] in
lemma reassoc (t : C → G) :
    ((assoc X Y W).symm.before Z) ≫ᵢ (d.pad (p ⊗ₚ q)).lever r t =
      ((d.pad q).pad p).lever r t ≫ᵢ (assoc X Y W).symm.before Z := by
  rw [lever_pad, lever_pad, lever_pad]
  cable

lemma pitch_reassoc (F : BS (X ⊗ᵣ Y ⊗ᵣ W)) (t : C → G) (a) :
    (d.pad (p ⊗ₚ q)).pitch (F.mv (assoc ..).symm) r t a =
      ((d.pad q).pad p).pitch F r t a := by
  unfold pitch tug
  rw [← mv_before, ← mv_seq, reassoc, mv_seq, call_mv]

variable {d p q}
variable {i : Ink T} {a : ℝ}

lemma Guard.pad {F H} (h : d.Guard i F H a) (q : Leaf T B Y) :
    (d.pad q).Guard i (0 ⊗ₛ F) (0 ⊗ₛ H) a := by
  intro S L _ _ _ _ M r g hg t Q
  rw [tug_pad, ← mv_swL (0 : BS Y) Q F, d_mv, d_tensR]
  exact h r hg t Q

lemma Guard.reassoc' {F H} (h : ((d.pad q).pad p).Guard i F (0 ⊗ₛ 0 ⊗ₛ H) a) :
    (d.pad (p ⊗ₚ q)).Guard i (F.mv (assoc ..).symm) (0 ⊗ₛ H) a := by
  rw [← tensor_zero_zero (A := X) (B := Y), ← mv_unassoc]
  intro S L _ _ _ _ M r g hg t Q
  unfold tug
  rw [← mv_before, ← mv_before, ← mv_seq, reassoc, mv_seq, d_mv]
  exact h r hg t Q

lemma Guard.close [i.Good] {F H} (h : d.Guard i F H a) : F.d H ≤ a := by
  let q := T.leaf Unit
  have hk : Fair (fun x : Unit => x) := FinLaw.map_id _
  have := h q hk (fun _ => 1) 0
  rw [i.err_zero q hk, tug, lever_one, mv_refl, d_tensR] at this
  simpa [volumeRate] using this
end Dial
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
