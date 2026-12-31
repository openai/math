module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Local
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rebate
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Costs and motions across local narrow beams
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace AuxiliaryRecurrence

variable {S : Static} {A B : Alphabet} {X Y Z : Screen S}
    {δ δ' M N : ℝ}

/-- Beam with rank distortion bounded above. -/
structure Narrow (b : Beam X Y) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  bound (A : Alphabet) : RankBound (@b.cut A) (1 + δ)

namespace Narrow
variable {b : Beam X Y}

lemma mono (h : Narrow b δ) (le : δ ≤ δ') : Narrow b δ' :=
  ⟨h.nonneg.trans le, fun A _ _ hxy =>
    (h.bound A hxy).trans (mul_le_mul_of_nonneg_right
      (by linarith) (sub_nonneg.mpr (rk_mono hxy)))⟩

lemma comp {c : Beam Y Z} (h : Narrow c δ) (k : Narrow b δ') {d}
    (le : (1+δ)*(1+δ') ≤ 1+d) :
    Narrow (c.comp b) d where
  nonneg := by nlinarith [h.nonneg,k.nonneg]
  bound A _ _ hxy := by
    refine (h.bound A (b.monotone hxy)).trans
      ((mul_le_mul_of_nonneg_left (k.bound A hxy) (by linarith [h.nonneg])).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right le (sub_nonneg.mpr (rk_mono hxy))

lemma thin (h : Narrow b δ) : Beam.Thin (fun _ : Unit => b) (fun _ => 1) (1+δ) :=
  Beam.Thin.single (add_nonneg zero_le_one h.nonneg) h.bound

lemma dist_le (h : Narrow b δ) (F G : X.Flag A) :
    dist (b.flag F) (b.flag G) ≤ (1+δ) * dist F G := by
  have hs : dist (b.flag F) (b.flag G)^2 ≤ (1+δ) * dist F G^2 := by
    simpa using h.thin.dist_sq_le F G
  have := h.nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hs.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

lemma transfer (h : Narrow b δ) (rank : Y.rank = 1)
    (hm : 0 ≤ M) (hn : 0 ≤ N) {F G : X.Flag A}
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    |(b.flag F).pair (b.flag G) - b.rebate F G - F.pair G| ≤ 7*δ*M*N := by
  have hb : Beam.Balanced (fun _ : Unit => b) (fun _ => 1) δ :=
    ⟨h.thin, h.nonneg, by simpa [rank] using
      ((sub_le_self X.rank h.nonneg).trans X.rank_le_one)⟩
  simpa using hb.pair_sub_rebate hm hn hf hg

end Narrow

lemma pair_exact {b : Beam X Y} (h : b.Exact)
    (rk_eq : ∀ {A} (x : X.Cut A), rk (b.cut x) = rk x) (rank : Y.rank = 1)
    (hm : 0 ≤ M) (hn : 0 ≤ N) {F G : X.Flag A}
    (hf : F.InRange (-M) M) (hg : G.InRange (-N) N) :
    (b.flag F).pair (b.flag G) = F.pair G := by
  have hb : Narrow b 0 :=
    ⟨le_rfl, fun _ _ _ _ => by rw [rk_eq,rk_eq,add_zero,one_mul]⟩
  simpa [h.rebate_eq_zero, sub_eq_zero] using hb.transfer rank hm hn hf hg

variable {κ ι : Type} [Fintype κ] [Fintype ι]

/-- Primitives for propagation of bounded prices / displacement
through a moderately narrowing local beam. -/
structure Bridge (U : Stage S κ A) (V : Stage S ι A) (t : ι → κ)
    (b : Beam U.toScreen V.toScreen) (δ ε : ℝ) : Prop where
  left : U.Sound
  right : V.Sound
  rank : V.rank = 1
  narrow : Narrow b δ
  loc : U.Local V.toScene t b
  slip : dist (b.flag U.point) V.point ≤ ε

namespace Bridge
variable {U : Stage S κ A} {V : Stage S ι A} {t : ι → κ}
    {b : Beam U.toScreen V.toScreen} {ε : ℝ}
    (h : Bridge U V t b δ ε)
include h

lemma base (D : S.Flag B) : dist (b.flag (U.base D)) (V.base D) ≤ ε := by
  rw [Stage.base, Stage.base, Beam.flag_adjoin, Screen.dist_adjoin_left]
  exact h.slip

lemma cost (hm : 0 ≤ M) (hn : 0 ≤ N) {D : S.Flag B} {F : κ → S.Flag (A.prod B)}
    (hd : (U.base D).InRange (-M) M) (hf : ∀ i, (F i).InRange (-N) N) :
    V.cost D (F ∘ t) ≤ U.cost D F + (7*δ*M*N + ε*N) := by
  unfold Stage.cost
  rw [← Scene.Local.draw h.loc h.left h.right]
  have hF := h.left.draw_inRange hf
  have beam := (abs_le.mp (h.narrow.transfer h.rank hm hn hd hF)).1
  have lip := (abs_le.mp (abs_pairing_sub_le
    (b.flag (U.base D)) (V.base D) (b.flag (U.draw F)))).2
  rw [Score2.pairing_eq, Score2.pairing_eq] at lip
  have norm := dist_zero_le_abs (b.flag_inRange hF) (V.rk_le_one _)
  rw [abs_of_nonneg hn] at norm
  have bound := lip.trans (mul_le_mul (h.base D) norm dist_nonneg
    (dist_nonneg.trans h.slip))
  linarith [b.rebate_nonneg (U.base D) (U.draw F)]

lemma motion (D : S.Flag B) (k : κ → (A.prod B).Gate (A.prod B)) :
    V.motion D (k ∘ t) ≤ (1+δ) * U.motion D k + 2*ε := by
  have beam := h.narrow.dist_le (U.base D) (U.act k (U.base D))
  rw [Scene.Local.act h.loc h.left h.right] at beam
  unfold Stage.motion
  refine (dist_triangle4 _ (b.flag (U.base D))
    (V.act (k ∘ t) (b.flag (U.base D))) _).trans ?_
  rw [h.right.dist_act, dist_comm (V.base D)]
  linarith [h.base D]

end Bridge
end AuxiliaryRecurrence
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
