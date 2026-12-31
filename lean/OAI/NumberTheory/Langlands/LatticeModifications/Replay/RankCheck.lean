module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import Mathlib.Tactic.Linarith

/-! # Transporting a rank test -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

namespace RankCheck

variable {C D : Ac.{0}} [Abel C] [Abel D]
variable (l : Length C ℝ) {W X Y Z : C}

lemma le_rk (f : Mor X Y) (g : Mor X Z) (x : Mor W X) :
    l.rk (x ≫ₐ f) ≤ l.rk (x ≫ₐ g) + l.sb (f.push g.ker) := by
  let A := (x ≫ₐ g).ker
  have u : x.push A ≤ g.ker := by
    rw [Mor.push_le_iff]
    exact (Mor.ker_seq _ _).le
  have v := l.le_rk_seq_add A.incl (x ≫ₐ f)
  rw [l.rk_incl,l.rk_incl_seq,Mor.seq_push] at v
  linarith only [v,l.ker_add_rk (x ≫ₐ g),l.sb_mono (f.push_mono u)]

variable (m : Length D ℝ) (F : AF C D) (ex : F.Exact) (len : ∀ X, m (F X) = l X)
variable {δ : ℝ}

include ex len

lemma one (f : Mor X Y) (g : Mor X Z)
    (h : ∀ V (x : Mor V X), l.rk (x ≫ₐ f) - l.rk (x ≫ₐ g) ≤ δ)
    {U} (x : Mor U (F X)) :
    m.rk (x ≫ₐ F.map f) - m.rk (x ≫ₐ F.map g) ≤ δ := by
  have w := h _ g.ker.incl
  rw [show g.ker.incl ≫ₐ g = 0 by rw [←Mor.range_le_ker_iff,Sb.range_incl],
    l.rk_zero, sub_zero, l.rk_incl_seq] at w
  have v := le_rk m (F.map f) (F.map g) x
  rw [← ex.sub_ker,← ex.sub_push,← m.precomp_sb ex,
    show (m.precomp ex).sb (f.push g.ker) = l.sb (f.push g.ker) from len _] at v
  linarith

lemma via {K : Type} [Fintype K] {A : K → C}
    (f : ∀ i, Mor (A i) Y) (g : ∀ i, Mor (A i) Z)
    (h : ∀ V (x : ∀ i, Mor V (A i)),
      |l.rk (∑ i, x i ≫ₐ f i) - l.rk (∑ i, x i ≫ₐ g i)| ≤ δ)
    {U} (x : ∀ i, Mor U (F (A i))) :
    |m.rk (∑ i, x i ≫ₐ F.map (f i)) - m.rk (∑ i, x i ≫ₐ F.map (g i))| ≤ δ := by
  let y := ∑ i, x i ≫ₐ F.map (bipro.incl A i)
  have e {Z} (e : ∀ i, Mor (A i) Z) :
      y ≫ₐ F.map (bipro.desc e) = ∑ i, x i ≫ₐ F.map (e i) := by
    simp [y,Mor.sum_seq,Mor.seq_assoc,← F.map_seq]
  have z (V) (b : Mor V (bipro A)) :
      |l.rk (b ≫ₐ bipro.desc f) - l.rk (b ≫ₐ bipro.desc g)| ≤ δ := by
    simp only [bipro.desc_eq_sum,Mor.seq_sum,← Mor.seq_assoc]
    exact h V (fun i => b ≫ₐ bipro.proj A i)
  rw [← e, ← e,abs_sub_le_iff]
  exact ⟨one l m F ex len _ _ (fun V b => (abs_sub_le_iff.mp (z V b)).1) _,
    one l m F ex len _ _ (fun V b => (abs_sub_le_iff.mp (z V b)).2) _⟩

end RankCheck
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
