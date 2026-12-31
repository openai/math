module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point

/-! Fully marked points and residual strings. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge

open AG

variable {R : Roster} {S : Shape R} (b : Badge S R.home)

def coast : S.Coast := b.score.strings

lemma coast_act (a h) : (b.act a h).coast = b.coast := b.strings_act ..

lemma coast_surjective : Function.Surjective (coast (S := S)) := by
  exact Shape.Score.strings_surjective.comp (Badge.scoreEquiv S R.home).surjective

private lemma of_transport (G : Ground) {P : Profile G.n G.E}
    (j : G.J) (x y : (Tags.rational G.p P G.σ G.k).Framed)
    (hd : y.data = x.data) (hc : y.close = J.gauge j * x.close) :
    y.string = G.traj j x.string := by
  unfold Ground.traj
  erw [← Tags.Framed.transport_string]
  exact congrArg Tags.Framed.string (Tags.Framed.ext hd hc)

lemma coast_smul (j : R.JAll) :
    (j • b).coast = b.coast.traj j := by
  funext i
  refine of_transport R.toGround (P := S.profile i)
    (j i) (b.score i) ((j • b).score i) rfl ?_
  change R.ratConst R.home (j i) * b.g i = J.gauge (j i) * b.g i
  refine congrArg (· * b.g i) ?_
  change R.ratMap (fromBase R.home) (J.gauge (j i)) = _
  rw [show fromBase R.home = _ from fromBase_baseAlg]
  exact R.ratMap_id _

lemma coast_stab :
    b.coast.stab = b.stabilizer := by
  ext j
  rw [Shape.Coast.mem_stab, ← b.coast_smul]
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := Badge.exists_act (b := b) (b' := j • b) h.symm
    exact ⟨a,ha,e.symm⟩
  · rintro ⟨a,ha,e⟩
    rw [e, coast_act]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge

