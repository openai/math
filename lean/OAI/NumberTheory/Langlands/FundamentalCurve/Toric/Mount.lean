module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mosaic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Survival
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Link
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSTrim
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRoof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Comparison on full grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R]
variable {A X B : Reg R} {ι : Type}

/-- Mount copies of F on grid cells, all below Y. -/
def Mount (x : ι → A.Cut) (e : ι → Link B X) (F : BS B) (Y : BS (A ⊗ᵣ X)) :=
  ∀ i t, (x i).tensor ((F.mv (e i)).s.ge t) ≤ Y.s.ge t

namespace Mount
variable {x : ι → A.Cut} {e : ι → Link B X} {F G : BS B} {Y Z : BS (A ⊗ᵣ X)}

lemma sup (h : Mount x e F Y) (k : Mount x e G Z) :
    Mount x e (F ⊔ G) (Y ⊔ Z) := by
  intro i t
  rw [BS.mv_sup, BS.sup_s, BS.sup_s, Score.ge_sup, Score.ge_sup, Sb.tensor_sup]
  exact sup_le_sup (h i t) (k i t)

lemma inf (h : Mount x e F Y) (k : Mount x e G Z) :
    Mount x e (F ⊓ G) (Y ⊓ Z) := by
  intro i t
  rw [BS.mv_inf, BS.inf_s, BS.inf_s, Score.ge_inf, Score.ge_inf]
  exact le_inf
    ((Sb.tensor_mono le_rfl inf_le_left).trans (h i t))
    ((Sb.tensor_mono le_rfl inf_le_right).trans (k i t))

lemma move (h : Mount x e F Y) {g : Link B B} {l : Link X X}
    (k : ∀ i, e i ≫ᵢ l = g ≫ᵢ e i) :
    Mount x e (F.mv g) (Y.mv (l.before A)) := by
  intro i t
  rw [← BS.mv_seq, ← k, BS.mv_seq]
  change (x i).tensor (l.iso.hom.push _) ≤ (aid _ ⊗ₐ l.iso.hom).push (Y.s.ge t)
  refine le_trans ?_ (Mor.push_mono _ (h i t))
  rw [Sb.push_tensor, Mor.aid_push]

variable [Finite ι]

lemma sur (h : Mount x e F Y) (c : Covers ⊤ x) (t : ℝ) :
    F.sur t ≤ Y.sur t :=
  mosaic c _ _ fun i => ⟨_, (F.sur_mv (e i) t).ge, h i t⟩

lemma mean (h : Mount x e F Y) (c : Covers ⊤ x) :
    F.mean ≤ Y.mean := BS.mean_le_of_sur (h.sur c)

lemma compare (h : Mount x e F Y) (k : Mount x e G Z) (c : Covers ⊤ x) :
    |F.d₁ G - Y.d₁ Z| ≤ Y.mean-F.mean + (Z.mean-G.mean) := by
  have u := (h.sup k).mean c
  have v := (h.inf k).mean c
  rw [BS.d₁_eq, BS.d₁_eq, rdist_eq, rdist_eq]
  change |(F ⊔ G).mean - (F ⊓ G).mean - ((Y ⊔ Z).mean - (Y ⊓ Z).mean)| ≤ _
  rw [abs_le]
  constructor <;> linarith [F.mean_modular G, Y.mean_modular Z]

lemma shift (h : Mount x e F Y) (c : Covers ⊤ x)
    {g : Link B B} {l : Link X X} (k : ∀ i, e i ≫ᵢ l = g ≫ᵢ e i) :
    |F.d₁ (F.mv g) - Y.d₁ (Y.mv (l.before A))| ≤ 2 * (Y.mean-F.mean) := by
  simpa only [BS.mean_mv, two_mul] using h.compare (h.move k) c

end Mount
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
