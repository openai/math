module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Peel
public import OAI.NumberTheory.Langlands.Serving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving

/-!
Summing physical prices over roots: pointwise only one root can contribute.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall


open _root_.CategoryTheory
attribute [local instance_reducible] Roster.duo
variable {R : Roster} {S : Shape R} {I : Type} {l : ℕ}

private lemma shade_of_coast_smul {b b' : Wall.Badge S R.home} {j : R.JAll}
    (h : (j • b').coast = b.coast) :
    Axle.spot (b'.low l) ∈ b.shade l := by
  obtain ⟨a,ha,e⟩ := Wall.Badge.exists_act (b:=b) (b':=j • b') h.symm
  have z := (S.gd _).stable_hull {Axle.spot (b.low l)} (Axle.spot (b.arrow a ha l))
  simp only [Axle.spot, ← bpt_comp, Category.assoc, ofPoint_comp,
    Wall.Badge.tgt_arrow, e] at z
  exact z.mp ((S.gd l).mem_hull_singleton _)

namespace Serving
variable {F : FieldOver R.toGround} {D : Setting R} {K : Type}
  {g : Serving D S F K} {t : unitBall F.K} {v κ r H : ℝ}
  {b : Wall.Badge S R.home} {A : Set D.Stone}

lemma Prepared.shade (h : g.Prepared t v κ r H b A) {x : (Scene.residual S F).Framed}
    {d} (hp : g.price x.strings d ≠ 0) :
    Axle.spot (x.pilot.badge.low l) ∈ b.shade l := by
  obtain ⟨s,hs⟩ := Function.ne_iff.mp hp
  obtain ⟨j,hj⟩ := (h.weather s).self.support x d hs
  have he := hj.1
  rw [h.badge, x.pilot_smul] at he
  exact shade_of_coast_smul (j:=j⁻¹) he

end Serving

variable {F : FieldOver R.toGround} {D : Setting R.duo} {K : Type}

def table [Fintype I] (g : I → Serving D S.duo F K)
    (x : (Scene.residual S.duo F).Strings) (d : D.Stone) : Snack K → ℝ :=
  ∑ i, (g i).price x d

variable {g : I → Serving D S.duo F K} {t : unitBall F.K} {v κ r H : ℝ}
  {b : I → Wall.Badge S R.home} {A : I → Set D.Stone}

lemma price_unique (ho : Orchard b l)
    (hs : ∀ i, (g i).Prepared t v κ r H (b i).twin (A i))
    {x : (Scene.residual S.duo F).Strings} {d : D.Stone} {i i' : I}
    (h : (g i).price x d ≠ 0) (h' : (g i').price x d ≠ 0) : i = i' := by
  by_contra e
  obtain ⟨x,rfl⟩ := Scene.strings_surjective x
  exact Set.disjoint_left.mp (ho.apart e)
    ((b i).peel_shade false ((hs i).shade h))
    ((b i').peel_shade false ((hs i').shade h'))

variable [Fintype I]

lemma table_single (ho : Orchard b l)
    (hs : ∀ i, (g i).Prepared t v κ r H (b i).twin (A i))
    {x : (Scene.residual S.duo F).Strings} {d : D.Stone} {i : I}
    (h : (g i).price x d ≠ 0) : table g x d = (g i).price x d :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun _ _ hn => by_contra fun h' => hn (price_unique ho hs h' h))

lemma table_cases (ho : Orchard b l)
    (hs : ∀ i, (g i).Prepared t v κ r H (b i).twin (A i))
    (x : (Scene.residual S.duo F).Strings) (d : D.Stone) :
    table g x d = 0 ∨ ∃ i, table g x d = (g i).price x d := by
  by_cases e : ∃ i, (g i).price x d ≠ 0
  · obtain ⟨i,h⟩ := e
    exact Or.inr ⟨i,table_single ho hs h⟩
  push Not at e
  simp [table,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
