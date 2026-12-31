module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted

/-!
# Grant on a creator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Lab Wall XP AG AG.Space _root_.Filter

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ}

def Thrifty (adm : Tickets A d) (reg : Regalia S.Panel)
    (u : S.Panel → σ → ℝ) :=
  ∃ t b, ∀ n (g : A.Award d), adm n g.X g.v → g.Valid n → g.Star reg u →
    g.Cheap t b (orthant σ).unit

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E]
  [WTProgram R]
  {B : Scene (orthant σ)} {M : Lab (Option σ)}
  {mode : Seal.Mode} {p : (A.alcove d).Bounty (B.sec mode)}
  {X : BP.Gadget B M} {T : Tariff}
  {m : Brocade S} {c : m.Seal A.D} {U : Set A.D.Stone}
  {reg : Regalia S.Panel} {u : S.Panel → σ → ℝ}
  {i : R.I} {j : ℕ}
  {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}

theorem Grant.maker [NeBot (atTop : Filter A.Rig)]
    (g : Grant mode p X T (fares A d m c U))
    (h : m.Makes A d c j reg i made)
    (cheap : Thrifty (fares A d m c U) reg u)
    (lift : d.Lifts u) (coin : A.D.Coin U)
    (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small) :
    ∃ k, BP.Credit mode (railPath σ) X
      (some (reg.correction (fun i => duo (u i) 0) (duo 0 (-1)))) k
      (fun Z => p.price i j made Z (A.D.plaques.chip hs)) := by
  have awards (n) : ∃ a : A.Award d,
      a.Valid n ∧ a.Report reg u True 1 ∧ fares A d m c U n a.X a.v ∧
        ∀ μ, (A.alcove d).Trusted μ →
          a.inspect μ = μ.cost i j made (A.D.plaques.chip hs) := by
    obtain ⟨_,_,_,_,v,s,f,e⟩ := (h u lift U coin hs n).exists
    exact ⟨_,v,Ordnance.Award.star_iff.mp s,f,
      fun _ t => (e _ t).trans (Ordnance.ChartBook.Stamp.cost_apply ..).symm⟩
  choose a v rep fee val using awards
  obtain ⟨t,b,r⟩ := cheap
  have l (n) := r n _ (fee n) (v n) (Ordnance.Award.star_iff.mpr (rep n))
  let s : A.Anthem d (orthant σ).unit t.j :=
    ⟨a,v,⟨_,rfl,_,l⟩,fun t n => (val n _ t).trans (val 1 _ t).symm⟩
  have e (Z) : s.inspect (p.stamp Z) = p.price i j made Z (A.D.plaques.chip hs) :=
    val 1 _ (g.pays.trusted Z g.valid.staffed)
  rw [← funext e]
  exact ⟨_, (g.score s reg u True 1 fee rep l).maker⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
