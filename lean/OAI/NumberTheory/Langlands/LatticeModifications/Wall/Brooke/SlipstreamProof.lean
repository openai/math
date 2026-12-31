module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Slipstream
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Hull.Riser

/-!
# Transfer of deposits to a richer fibre
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

variable {R : Roster} {S : Shape R}
variable {O : Layer S}

variable {T : Trait S}

lemma model_pb (M : Model O T) :
    IsPullback M.farm.spIncl M.farm.special.map M.map O.spIncl :=
  pb.isPullback ..

abbrev barge (M : Model O T) := shape M.farm (model_pb M)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [Sound R] [ChartDimAPI R.k]
variable [Gauge R]
variable [ECyAPI R.k] [ChowPointAPI R.k]
variable [MiniEtaleAPI R.k]
variable {P : Payload R.k}

theorem slipstreamAPI : SlipstreamAPI R where
  room hp := load_room hp
  transfer {S O O' _ M θ P N W} h hm hl hd hp f he _ hb g hg Z K a b hr u v s gap l e e' := by
    let : NeZero O.level := ⟨hl.ne'⟩
    let := h.neZero
    let A := barge M
    have ha : A.GoodSize (O.fdim S.dim) := ⟨hm.layer,hm.charted,hd⟩
    obtain ⟨hm',hdry⟩ := Hull.holds_product ha h.payload hm.proper hm.iso hp hr
    let j := prod.lift g W.view
    have hj : j ≫ cross P M.map = W.pair ≫ cross P f.map :=
      (prod.isPullback ..).hom_ext hg rfl

    have ec : gap ≫ v ≫ (A.product P hr).i = N.spIncl ≫ j :=
      (prod.isPullback ..).hom_ext e e'
    obtain ⟨hp',dk,hh⟩ := hm'.travel h.holds f he hb hj s gap l ec
    refine ⟨hp',hm'.special,dk,?_⟩
    rw [deposit M.farm (model_pb M) rfl, ← h.dry_current]
    rw [hdry] at hh
    exact hh

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
