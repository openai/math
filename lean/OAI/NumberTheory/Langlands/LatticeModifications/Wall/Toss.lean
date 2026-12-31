module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloak.Solar
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.Kite
public import OAI.NumberTheory.Langlands.AG.Wing.Lit
import OAI.NumberTheory.Langlands.AG.Wing.Crowd
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound

/-! # Normalization coefficient -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [AG.Good (pt R.k)]

namespace Shape

variable (S) (l)

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [AG.Good (pt R.k)] in
lemma solar_dim : Cloak.massDim S l = Nat.card (S.Full l) :=
  (S.overhead_dim l).trans (by rw [Nat.card_eq_fintype_card])

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [AG.Good (pt R.k)] in
lemma clip_pow (n : ℕ+) :
    S.clip l 1 ^ (n : ℕ) = S.clip l n := by
  refine QC.Sec.ext fun A x => ?_
  have e := map_pow (QC.Sec.evalAlgHom x) (S.clip l 1) (n : ℕ)
  refine e.trans ?_
  let a : R.Coord A := x.1
  change (core.proj R.p A).hom (a ^ 1) ^ (n : ℕ) = (core.proj R.p A).hom (a ^ (n : ℕ))
  rw [pow_one,map_pow]

end Shape

namespace Kite

open AG.Wing

variable {ι : Type} {K : Kite S ι l} {n : ℕ+}
  {z : Cy (Layer.plain S l).space}

structure Toss (z : Cy (Layer.plain S l).space) (r : ℚ) : Prop where
  total : Cy.classMap _ (r • z) = ECy.eval (𝟙 _) (Layer.plain S l).streamWater
  mass [NeZero l] :
    Cy.classMap _ (r • Cy.push (inv (S.script l)) (Cy.fundPerf R.p (S.table l))) =
      (S.atlasOp l).eval (ptClass R.k)

variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [EulerOnAPI R.k]
  [ChartChowAPI R.k]

lemma toss (hm : Morning S l)
    [PreirreducibleSpace (Layer.plain S l).space.Pt]
    (h : K.Good T n)
    (e : K.F.Ready (Nat.card (S.Full l)) z ((n:ℕ):ℚ)) :
    ∃ r, Toss z r := by
  have := hm.plain.good
  have := hm.atlas.good
  have hi := BProper.iso (inv (S.script l))
  have := hi.rep.source
  obtain ⟨y,dy,eq⟩ := Cy.classMap_surj (ECy.eval_grade (𝟙 _) (Layer.plain S l).streamWater)
  have u : y ∈ Cy.graded _ ((Nat.card (S.Full l) + 1 : ℕ) : ℤ) := by
    push_cast
    rw [← S.solar_dim]
    exact dy
  obtain ⟨r,rfl⟩ := e.full.scalar u
  refine ⟨r, eq, ?_⟩
  intro _
  rw [← hm.olive, ← eq]
  symm
  refine Cy.eulerAt_eval_pow _ hm.carries n.pos ?_
  rw [S.clip_pow,← h.clip,map_smul,e.cut,h.flam,Shape.flam,
      Cy.push_comp hi hm.carries.proper,map_smul,smul_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
