module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Load
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Swatch

/-!
# Coin additivity by a two-color post
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

variable {P : Post A σ Unit X} {Q : Post A σ Bool Y} {b : A.ChartBook σ}
    {j : ℕ} {ξ : X.E} {η ζ γ : Y.E}

lemma issues_valid (port : A.D.Portrait)
    (v : P.Valid b) (s : Q.soon.NeBot)
    (u : P.U = Q.U) (o : P.O = Q.O)
    (ships : P.Ships Q j ξ η (.refl ..) (fun x y => y.Reads 1 0 Dye.all x P.U))
    (f : P.Ships Q j ξ ζ (.refl ..) (fun x y => y.Reads 1 0 (Dye.side false) x P.U))
    (g : P.Ships Q j ξ γ (.refl ..) (fun x y => y.Reads 1 0 (Dye.side true) x P.U))
    (m : Q.Mixes b j η ζ γ 1) :
    P.Issues j ξ (fun w => w.Valid b) := by
  intro i r
  refine ⟨v.co,v.patrol,port _ v.co _ v.compact v.pitch,?_,?_,?_,?_⟩
  · intro δ c h
    obtain ⟨z,hz,l,-⟩ := v.activate i (Dye.ok_one δ h)
    exact ⟨z,hz,⟨l⟩⟩
  · intro δ c h; exact v.unique i (Dye.ok_one δ h)
  · intro δ out c h
    have e := v.blank i (Dye.ok_one δ h) (Dye.ok_one δ (coin_empty ..)) rfl out
    simp only [Offer.leaf,Recipe.offer]
    rw [e.1,e.2]
  · intro δ c c' d h k l
    obtain ⟨y,ok,p,q,v⟩ := Dye.fork δ d h k l
    have ok' : Q.Ok y := by unfold Ok; rw [← u,← o]; exact ok
    exact m.mix s
      (ships (Dye.ok_one δ l) ok' p r)
      (f (Dye.ok_one δ h) ok' q r)
      (g (Dye.ok_one δ k) ok' v r)

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
