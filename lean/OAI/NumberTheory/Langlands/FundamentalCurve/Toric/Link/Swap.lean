module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Escape
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

/-!
# End interchanges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [NeutralTensor R]
variable {A B C D : Reg R}
variable {Z W : Reg R}

namespace Link
variable {e f : On A Z} {g h : On B W}

lemma zip_seq (e f : On A Z) (g h : On B W) :
    e.zip g ≫ᵢ f.zip h = (e ≫ᵢ f).zip (g ≫ᵢ h) := by unfold zip; cable

lemma zip_before (r : Link Z Z) (s : Link W W) :
    (r.before A).zip (s.before B) = (r ⊗ᵢ s).before (A ⊗ᵣ B) := by unfold zip; cable

lemma Swap.zip (l : Swap e f) (m : Swap g h) :
    Swap (e.zip g) (f.zip h) := by
  obtain ⟨r,d,x,y⟩ := l
  obtain ⟨s,t,u,v⟩ := m
  refine ⟨r ⊗ᵢ s, d.zip t, ?_, ?_⟩
  · rw [zip_seq, x, u, ← zip_seq, zip_before]
  · rw [zip_seq, y, v, ← zip_seq, zip_before]

lemma Swap.refl (e : On A Z) : Swap e e :=
  ⟨Link.refl _, Link.refl _, by cable, by cable⟩

variable [Coherent R]

private lemma see_turn (r : Link Z Z) (d : On A Z)
    (x : e ≫ᵢ d = r.before A ≫ᵢ f) (F : BS (B ⊗ᵣ A)) :
    ((ending e).see F).mv (d.before B) = (ending f).see F := by
  simp only [Shot.see, ending]
  calc
    _ = (F ⊗ₛ 0).mv (assoc .. ≫ᵢ (e ≫ᵢ d).before B) := by routing
    _ = ((F ⊗ₛ 0).mv (r.before (B ⊗ᵣ A))).mv (assoc .. ≫ᵢ f.before B) := by
      rw [x]
      routing
    _ = _ := by rw [BS.mv_before, BS.mv_zero]

lemma Swap.diagonal_d (s : Swap g h) (e f : On A Z)
    (F : BS (C ⊗ᵣ A ⊗ᵣ B)) :
    ((ending (e.zip g)).see F).d ((ending (f.zip h)).see F) =
      ((ending (e.zip h)).see F).d ((ending (f.zip g)).see F) := by
  obtain ⟨r,d,x,y⟩ := s
  have m {a b : On B W} (k : On A Z) (z : a ≫ᵢ d = r.before B ≫ᵢ b) :
      k.zip a ≫ᵢ (Link.refl _).zip d =
        (Link.refl Z ⊗ᵢ r).before (A ⊗ᵣ B) ≫ᵢ k.zip b := by
    rw [zip_seq, z, ← zip_before, zip_seq]
    rw [show k ≫ᵢ Link.refl _ = (Link.refl Z).before A ≫ᵢ k by cable]
  rw [← BS.d_mv _ _ (((Link.refl _).zip d).before C),
    see_turn _ _ (m e x), see_turn _ _ (m f y)]

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
