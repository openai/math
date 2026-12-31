module

public import OAI.NumberTheory.Langlands.LatticeModifications.EarnAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Premium

/-!
# Earning via symbolic holding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space _root_.CategoryTheory Wall GD Rialto MvPolynomial Filter Earn

theorem Earn.claim (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
    [CourtAPI] [AmpleAPI] [Grass.API] [MassAPI R.k]
    [BevAPI R.k] [ChowModelAPI R.k] [Accept.API R.k]
    [ChartedAPI R.k] [FloorAPI R.k] [StampAPI] :
    EarnAPI R where
  inset := by
    intro S l E P a z idx b I i f bare A c c₀ n σ _ d u cu wr fr tm tb ba hd hu
    have h : Holding z idx b f bare A c c₀ n d u :=
      holding cu (wr.blow _ cu) fr tm tb ba hd hu
    refine ⟨fun U coin => ?_, h.thin⟩
    refine (h (map_zero _) coin).mono ?_
    rintro X ⟨v,w,p,q,t⟩
    exact ⟨v, w, q, p, t.back⟩
  crested := by
    intro S l E P a z idx b I i f bare A c c₀ n σ _ d u cu wr fr tm tb ba hd hu Λ crew
         q e eb hi p hp U coin
    have h : Holding z idx b f.toBrocade bare A c c₀ n d u :=
      holding cu (wr.blow _ cu) fr tm tb ba hd hu
    let r := Λ (p * f.graphCoeff (f.base.profile.dim - e))
    have he : aeval (front z idx) (contrast f.scale (f.base.train p e) r f.seer) = 0 := by
      rw [eval_contrast]
      exact sub_eq_zero.mpr (crew q e eb hi p hp)
    refine (h he coin).mono ?_
    rintro X ⟨v,w,pv,_,t⟩
    refine ⟨v, pv, ?_⟩
    have g := t.face
    rw [Counter.ink, eval_contrast] at g
    rw [Counter.npoly_zero, Counter.npoly_zero]
    exact g

end OAI.NumberTheory.Langlands.LatticeModifications
