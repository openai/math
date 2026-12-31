module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Compress
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pair

/-!
# Paired comparison
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

section
namespace Machine.Emb
variable {N : Ac.{0}} {P : Palette N}
variable (m : Machine P) (A B : Shape)

abbrev fanL : (m.plus (A.pair B)).Emb ((m.plus A).pair (Panel P B)) :=
  ⟨(Equiv.sumAssoc ..).symm.toEmbedding, .inl ..⟩

abbrev fanR : (m.plus (A.pair B)).Emb ((Panel P A).pair (m.plus B)) :=
  ⟨((Equiv.sumAssoc ..).symm.trans
    (((Equiv.sumComm ..).sumCongr (Equiv.refl _)).trans (Equiv.sumAssoc ..))).toEmbedding,
    .inr ..⟩

end Machine.Emb
end

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

variable {B : Shape}
open Machine.Emb

namespace ModeAlg
variable (M)


private lemma see_joint (X : M.Sq (m.plus A).A.pos) (Y : M.Sq (m.plus B).A.pos)
    (p : M.Rect A.pos Unit) (q : M.Rect B.pos Unit)
    (e : X.toBlocks₁₁ = Y.toBlocks₁₁) (z : X.toBlocks₁₂ * p = Y.toBlocks₁₂ * q) :
    let f := (fanL m A B).a
    let g := (fanR m A B).a
    M.see ((M.attach X 0 Y.toBlocks₂₂).submatrix f f) (fromRows p q) =
      M.see ((M.attach X.toBlocks₂₂ 0 Y).submatrix g g) (fromRows p q) := by
  intro f g
  let U := (M.attach X 0 Y.toBlocks₂₂).submatrix f f
  let W := (M.attach X.toBlocks₂₂ 0 Y).submatrix g g
  have h : U.toBlocks₂₂ = W.toBlocks₂₂ := by
    refine Matrix.ext ?_; rintro (_|_) (_|_) <;> rfl
  have k : U.toBlocks₁₂ = fromCols X.toBlocks₁₂ 0 := by
    refine Matrix.ext ?_; rintro _ (_|_) <;> rfl
  have k' : W.toBlocks₁₂ = fromCols 0 Y.toBlocks₁₂ := by
    refine Matrix.ext ?_; rintro _ (_|_)
    · exact star_zero M.Mat
    · rfl
  have b : U.toBlocks₁₁ = W.toBlocks₁₁ := e
  rw [see, see, b, k, k', fromCols_mul_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add, z, h]

end ModeAlg

namespace Voice.Joint
variable {V : Voice D} {p : V.Air A} {q : V.Air B} {r : V.Air (A.pair B)}
variable (h : V.Joint p q r)
include h

private lemma tune_left (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    (i : (m.plus A).Emb n) (j : (Panel D.P B).Emb d)
    (gn : D.Green n) (gd : D.Green d) (t : ℝ) :
    V.tune ((fanL m A B).trans (i.pair j)) r t J = V.tune i p t J := by
  unfold tune
  rw [← h.left _ j.a _ _ _ gn gd ht]
  congr 1
  exact Function.Embedding.ext (by rintro (_|_) <;> rfl)

private lemma tune_right (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    (i : (Panel D.P A).Emb n) (j : (m.plus B).Emb d)
    (gn : D.Green n) (gd : D.Green d) (t : ℝ) :
    V.tune ((fanR m A B).trans (i.pair j)) r t J = V.tune j q t J := by
  unfold tune
  rw [← h.right i.a _ _ _ _ gn gd ht]
  congr 1
  exact Function.Embedding.ext (by rintro (_|_) <;> rfl)

end Voice.Joint

namespace Voice.Audible
variable [SurfaceTheorem]
variable {V : Voice D}

lemma compare_key (v : V.Audible)
    {q : V.Air B} {l : M.Rect Unit B.pos} (hq : V.live q = true)
    (hl : l * V.col q = M.eye _)
    (p : V.Air A) (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    {X Y} (hx : D.Legal (m.plus A) X) {i : (m.plus A).Emb n} (hi : D.At i X)
    (hy : D.Legal (m.plus B) Y) {j : (m.plus B).Emb d} (hj : D.At j Y)
    (e : X.toBlocks₁₁ = Y.toBlocks₁₁)
    (z : X.toBlocks₁₂ * V.col p = Y.toBlocks₁₂ * V.col q) (t : ℝ) :
    V.tune i p t J = V.tune j q t J := by
  have u := hx.plus_right
  have w := hy.plus_right
  obtain ⟨_, i', hi'⟩ := u.exists_at
  obtain ⟨_, j', hj'⟩ := w.exists_at
  obtain ⟨r, h⟩ := v.joint p q hq
  rw [← h.tune_left J ht i j' hi.green hj'.green, ← h.tune_right J ht i' j hi'.green hj.green]
  have rleft : fromCols 0 l * V.col r = M.eye _ := by
    rw [h.col, fromCols_mul_fromRows, Matrix.zero_mul, zero_add, hl]
  have lfree : D.Free (fanL m A B) := by
    apply D.free_of_surj
    rintro (k|k)
    · exact ⟨k, rfl⟩
    · exact Empty.elim k
  have rfree : D.Free (fanR m A B) := by
    apply D.free_of_surj
    rintro (k|k)
    · exact Empty.elim k
    · exact ⟨k, rfl⟩
  refine v.tune_eq h.live J ht ((hx.pair w).restrict (fanL ..)) ((hi.pair hj').restrict lfree)
    ((u.pair hy).restrict (fanR ..)) ((hi'.pair hj).restrict rfree) ?_ rleft t
  rw [h.col]
  exact M.see_joint _ _ _ _ e z

end Voice.Audible
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
