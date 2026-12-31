module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Trio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Summer
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.TrancheGrade

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Trio

open Combinatorics.Langlands

variable {X Z L : Plate} {i : X.obj → L.obj} {k : Z.obj → L.obj}
    {n} {F : FlagChain X.obj n} {G : FlagChain Z.obj n} {B : FlagChain L.obj n}
    (t : Trio X Z L i k F G B)


lemma emb : Emb (X.graded F t.regX) (L.graded B t.regL) t.incl where
  mono := fun _ _ e j => t.mono j (e j)
  rank x := by
    change rk (_ : ∀ j, B.Cell j) = rk (_ : ∀ j, F.Cell j)
    erw [rk_pi,rk_pi]
    exact Finset.sum_congr rfl fun j _ => t.rank j _
  inf _ _ := funext fun j => t.inf j _ _
  onto y h := by
    choose x hx using fun j => t.onto j (y j) (h j)
    exact ⟨x,funext hx⟩
  reg x := forall_congr' fun j => t.reg j (x j)
  degree x hx := Finset.sum_congr (rfl : Finset.univ = _) fun j _ => t.degree j (x j) (hx j)

lemma join (x : ∀ j, F.Cell j) (z : ∀ j, G.Cell j) (j) :
    ((t.incl x ⊔ t.swap.incl z) j).val = i (x j).val ⊔ k (z j).val := by
  simp only [Pi.sup_apply,incl,RankIcc.val_sup,t.val,t.swap.val]
  apply le_antisymm
  · exact sup_le
      (sup_le_sup le_rfl (t.snd.mono (z j).lower))
      (sup_le le_sup_right ((t.fst.mono (x j).lower).trans le_sup_left))
  · exact sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)

lemma duet :
    Double (X.graded F t.regX) (Z.graded G t.regZ) (L.graded B t.regL)
      t.incl t.swap.incl := by
  have h : t.incl ⊤ ⊔ t.swap.incl ⊤ = ⊤ := by
    funext j
    exact RankIcc.ext ((t.join ⊤ ⊤ j).trans (t.hi j).symm)
  refine ⟨t.emb,t.swap.emb,?_,h,?_⟩
  · have a : rk (t.incl ⊤) = rk (⊤ : ∀ j, F.Cell j) := t.emb.rank _
    have b : rk (t.swap.incl ⊤) = rk (⊤ : ∀ j, G.Cell j) := t.swap.emb.rank _
    have e := rk_sup_add_rk_inf (t.incl ⊤) (t.swap.incl ⊤)
    rw [h,a,b,TrancheGrade.rk_grade,TrancheGrade.rk_grade,
      TrancheGrade.rk_grade,t.toDouble.rank_top] at e
    change Disjoint (t.incl ⊤) (t.swap.incl ⊤)
    rw [disjoint_iff]
    exact (eq_of_le_of_rk_ge bot_le (by rw [rk_bot]; linarith)).symm
  · apply LinearMap.ext
    intro V
    change (L.c.grade B t.regL).d V ⊤ =
      (X.c.grade F t.regX).d V ⊤ + (Z.c.grade G t.regZ).d V ⊤
    rw [TrancheGrade.total,TrancheGrade.total,TrancheGrade.total,
      Chart.d,t.toDouble.total]
    rfl

end Trio

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
