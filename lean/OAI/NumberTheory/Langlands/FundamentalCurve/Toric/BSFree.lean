module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallFn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ClearRank
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.RankSubScore
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps

/-!
# Free and simple scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

omit [Coherent R] in
lemma clear_product {a b : R.Bundle} {x : a.Cut} {y : b.Cut}
    (hx : a.Clear x) (hy : b.Clear y) :
    (a.tensor b).Clear (x.tensor y) := by
  change a.d x = 0 at hx
  change b.d y = 0 at hy
  rw [Bundle.Clear, Bundle.d_tensor, hx, hy]
  · simp
  · exact Bundle.d_ne_bot.mp (by simp [hx])
  · exact Bundle.d_ne_bot.mp (by simp [hy])

namespace BS
variable {F G : BS A}

lemma free_zero : (0 : BS A).Free := A.neutral.isRankSub_clear.over_zero

lemma Free.scale (f : F.Free) (r : ℝ) : (F.scale r).Free :=
  Score.Over.scale A.neutral.isRankSub_clear f r

lemma Free.add (f : F.Free) (g : G.Free) : (F+G).Free :=
  Score.Over.add A.neutral.isRankSub_clear f g

lemma Free.addConst (f : F.Free) (r : ℝ) : (F.addConst r).Free :=
  Score.Over.addConst A.neutral.isRankSub_clear f r

lemma Free.sup (f : F.Free) (g : G.Free) : (F ⊔ G).Free :=
  Score.Over.sup A.neutral.isRankSub_clear f g

lemma Free.mix (f : F.Free) (g : G.Free) (t : ℝ) : (F.mix G t).Free :=
  (f.scale _).add (g.scale _)

lemma Free.mv (f : F.Free) (e : Link A B) : (F.mv e).Free := by
  intro t
  exact (e.fits.hom.d_retract e.fits.inv e.iso.hom_inv (F.s.ge t)).trans (f t)

lemma ge_tensor_zero [NeutralTensor R] (F : BS A) (B : Reg R) (t : ℝ) :
    (F ⊗ₛ (0 : BS B)).s.ge t = (F.s.ge t).tensor ⊤ := by
  rw [tensor_zero_s, Sb.tensor_top]; rfl

lemma ge_zero_tensor [NeutralTensor R] (F : BS A) (B : Reg R) (t : ℝ) :
    ((0 : BS B) ⊗ₛ F).s.ge t = Sb.tensor ⊤ (F.s.ge t) := by
  rw [zero_tensor_s, Sb.top_tensor]; rfl

lemma Free.tensor [NeutralTensor R] {H : BS B}
    (f : F.Free) (h : H.Free) : (F ⊗ₛ H).Free := by
  rw [tensor_split]
  apply Free.add
  · intro t
    rw [ge_tensor_zero]
    exact clear_product (f t) B.neutral.isRankSub_clear.top_mem
  · intro t
    rw [ge_zero_tensor]
    exact clear_product A.neutral.isRankSub_clear.top_mem (h t)

lemma simple_zero : (0 : BS A).Simple := Score.finiteStep_zero

lemma Simple.scale (f : F.Simple) (r : ℝ) : (F.scale r).Simple :=
  Score.FiniteStep.scale f r

lemma Simple.add (f : F.Simple) (g : G.Simple) : (F+G).Simple :=
  Score.FiniteStep.add f g

lemma Simple.addConst (f : F.Simple) (r : ℝ) : (F.addConst r).Simple :=
  Score.FiniteStep.map f (·+r) (by intro x y h; dsimp; linarith)

lemma Simple.mv (f : F.Simple) (e : Link A B) : (F.mv e).Simple :=
  Score.FiniteStep.mapScore _ f

lemma Simple.tensor [NeutralTensor R] {H : BS B}
    (f : F.Simple) (h : H.Simple) : (F ⊗ₛ H).Simple :=
  Score.FiniteStep.tensor _ f h

lemma Simple.sup (f : F.Simple) (g : G.Simple) : (F ⊔ G).Simple :=
  (Set.Finite.image2 (· ⊔ ·) f g).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
