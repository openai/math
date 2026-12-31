module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Session
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Bright

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Mint Lamp Ordnance Filter Setting Lab Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ α β : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {D : Dial S τ}
  {a b : ℕ} {q r : Eon} {i : R.I} {j : ℕ}

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]
variable [ReelBase R] [Subsingleton R.I] [HomeAPI R]
  [Finite α] [Finite β]

omit [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [CarryAPI R.toGround] in
lemma home_enters (b : A.Body) (d0 : d.Valid)
    (h : q.Valid S a) :
    Post.Door A (homePost A d h i Unit) (homePost A d h i Unit)
      (.refl ..) 0 (.refl _) := by
  have e := GlowAPI.down h h (le_refl _) i Unit
  rw [h.down_refl] at e
  have sub : AG.Space.ptMap (Reed.Map.refl (h.reed i Unit)).f ⁻¹' h.band i Unit ⊆
      h.band i Unit := (Node.Map.refl (h.node i Unit)).sub
  have p := HomeAPI.straight b d0 (chamber_into A (takes_itself d)) e sub
  rw [Pi.one_apply,R.pitch_one] at p
  have m : capMap (Reed.Map.refl (h.reed i Unit)) sub = Node.Map.refl _ := by
    unfold capMap Node.Map.refl
    congr 1
    unfold Reframe.Equivariant.map GD.refl
    congr 1
    ext A g : 1
    exact Reframe.Arrow.ext rfl (Shape.Actor.lower_refl _)
  rw [m] at p
  exact ⟨p,le_rfl⟩
variable [ReelLegend R] [ReelLegible R]
variable [R.Valid] [ReelWarm R] [MarketAPI.{1} R] [CrownAPI S]
  (a0 : A.WTReady) (d0 : d.Valid)
include a0 d0

lemma year_hall {l} (le : A.floor ≤ l) (bl : S.Bright l) (q : Years S a l) :
    (homePost A d q.2.1 i Unit).Hall (A.alcove d) := by
  have h := q.2.1
  have lq := le.trans q.2.2
  obtain ⟨w,-,v⟩ := HomeAPI.city a0.body d0 i a le bl Unit
  have m := City.market (homeCity A d i a l Unit) (ReelWarm.shape i a bl Unit)
  refine ⟨HomeAPI.post a0.body d0 h lq i Unit, home_enters a0.body d0 h,
    fun e => v.equal (a := q) a0.portrait m e,
    fun c e => v.scale (a := q) a0.portrait m c e,
    fun c e => v.mixes (a := q) a0.portrait m c e,
    fun j xi => ?_⟩
  have sm (c : Bool → Option Unit) := fold_ships (j := j) a0.body d0 lq xi c
  refine Post.issues_valid a0.portrait (HomeAPI.post a0.body d0 h lq i Unit)
    (HomeAPI.post a0.body d0 h lq i Bool).soon
    rfl rfl (sm Dye.all) (sm _) (sm _) ?_
  have ee := h.recolor_mix i (c := Dye.all) (d := Dye.side false) (e := Dye.side true)
    rfl rfl rfl rfl xi
  rw [← Rat.cast_one (α := ℂ)]
  exact home_mixes a0 d0 lq 1 (by rw [ee, map_add, one_smul])

lemma home_hall (h : q.Valid S a) (le : A.floor ≤ q.l) (bl : S.Bright q.l) :
    (homePost A d h i Unit).Hall (A.alcove d) :=
  year_hall a0 d0 le bl ⟨q,h,le_rfl⟩

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
