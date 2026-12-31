module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Escape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Support

import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

/-!
# Independent shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {Z W : Reg R}
open Link BS

namespace Shot

variable (g : Shot A Z) (h : Shot B W)

def zip : Shot (A ⊗ᵣ B) (Z ⊗ᵣ W) :=
  ⟨g.b ⊗ₛ h.b, Link.zip g.act h.act⟩

lemma view_zip (F : BS A) (G : BS B) :
    (g.zip h).view (F ⊗ₛ G) = (g.view F).zip (h.view G) := by
  simp only [zip, view, Link.zip, BS.zip]
  rw [mv_seq, mv_weave, mv_seq, mv_tensor]

lemma see_zip (F : BS (C ⊗ᵣ A)) (G : BS (D ⊗ᵣ B)) :
    (g.zip h).see (F.zip G) =
      ((g.see F).zip (h.see G)).mv ((weave ..).before (C ⊗ᵣ D)) := by
  simp only [see, zip, BS.zip, Link.zip]
  rw [← mv_after, ← mv_tensor, ← mv_weave]
  routing


lemma view_mean (F : BS A) : (g.view F).mean = F.mean + g.b.mean := by
  rw [view, mean_mv, mean_tensor]

lemma see_mean (F : BS (C ⊗ᵣ A)) : (g.see F).mean = F.mean + g.b.mean := by
  rw [see, mean_mv, mean_tensor]

lemma see_sq (F : BS (C ⊗ᵣ A)) :
    (g.see F).sq = F.sq + g.b.sq + 2 * (F.mean * g.b.mean) := by
  rw [see, sq_mv, sq_tensor]

lemma d_sq_view_zip (g' : Shot A Z) (h' : Shot B W) (e : g.b.mean = g'.b.mean)
    (F : BS A) (G : BS B) :
    ((g.zip h).view (F ⊗ₛ G)).d ((g'.zip h').view (F ⊗ₛ G)) ^ 2 =
      (g.view F).d (g'.view F) ^ 2 + (h.view G).d (h'.view G) ^ 2 := by
  rw [view_zip, view_zip, BS.zip, BS.zip, d_mv, d_sq_tensor, view_mean g,
    view_mean g', e, sub_self, zero_mul, mul_zero, add_zero]

end Shot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
