module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Collect
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand

/-! # Assembling bare Trade -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} {c : S.Center} {A : Ordnance S} {n : ℕ+}

lemma Chronicle.trade_of_loose [LandAPI S] (k : c.Chronicle)
    (e : A.Epoch)
    (test : ∀ ⦃F : FieldOver R.toGround⦄ ⦃C : Scene S F⦄ ⦃t⦄, A.Active C t →
      ∀ σ, (∀ j, C.tag j = σ) → C.At (A.T.eval t))
    (hk : 0 < k.aperture) (h : k.Listed A.T n)
    (bank : (k.latch A.T n h).Bank k.aperture)
    (s : (k.latch A.T n h).Stocked A)
    (loose : (k.latch A.T n h).M.Loose A.N) :
    k.market.Trade A () n := by
  have b := e.body
  have a (X : A.Rig) : AG.Charted X.O.sp :=
    (LandAPI.habit X.cell.holds.valid).chart_sp
  constructor
  · exact hk
  all_goals simp only [k.prices n h]
  · exact s.issue b loose
  · exact fun p => p.unique b (a _)
  · exact fun d p => p.up d
  · exact fun p => p.coin
  · exact fun p => p.eff
  · exact fun p => p.below b
  · exact fun p => p.empty b (a _)
  · exact fun p r sub => (p.mono b (a _) r sub).below
  · exact fun p => p.apart b (a _)
  · exact fun p => p.union b (a _)
  · exact fun p => p.fund b bank hk
  · exact fun p w σ hw => p.read b w σ hw (e.cal w _) (test w σ hw)

lemma Chronicle.trade [LandAPI S] (k : c.Chronicle)
    (e : A.Epoch) (prec : A.N = .exactOnly S)
    (hk : 0 < k.aperture) (h : k.Listed A.T n)
    (bank : (k.latch A.T n h).Bank k.aperture)
    (s : (k.latch A.T n h).Stocked A) :
    k.market.Trade A () n :=
  k.trade_of_loose e (fun _ _ _ w _ _ => Latch.scene_exact w prec) hk h bank s
    (by rw [prec]; exact Model.loose_exact _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
