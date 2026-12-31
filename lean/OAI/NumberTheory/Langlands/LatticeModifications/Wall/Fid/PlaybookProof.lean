module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Playbook
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Splitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space
open scoped Flume

variable [Flume] {R : Roster} {S : Shape R} [ChartDimAPI R.k] [ECyAPI R.k] [Cup.API R.k]

lemma cutter {U : Space R.k} {G : GD U} {d} {μ : Cup.Degree G d} (h : μ.Valid) : Cutter μ where
  laws := h.laws
  resolve p q := resolved p.charted q (p.fresh h.fresh)
  stage p ch hj hF := Cup.Stage.comp ⟨ch,.of_closedImm ch p.charted hj,_,hF⟩ p

public theorem playbook_of [S.WeightLaw] [S.RateAPI] {C : Cadastre S} (c : Certified C) :
    Playbook C where
  raw l _ := cutter (S.weight l).valid
  screen r _ ho h := cutter (Shape.RateAPI.rated r ho h).valid
  formula := by
    intro O D P M W r ν z a hν i x hx θ hθ ls hl
    have : NeZero O.level := ⟨a.valid.high.ne'⟩
    have hd : O.fdim z.dim = S.overhead O.level + ls.length := by rw [hl]
    have hp : ∀ x ∈ ls, x ∈ Cup.port M.special.gd := fun _ _ =>
      a.facts.port a.present a.tiled _
    exact (a.facts.degree _ _ a.present hd hp).unique
      (c.rate.formula r _ ls a.valid.layer hν a.present hd hp)
      (a.formula i x hx hθ ls hl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
