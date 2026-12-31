module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Thrift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.BountyTrusted

/-!
# Uniform pricing cost for any shop taking the same tariff
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm
open _root_.Filter


open Lab Wall XP AG AG.Space

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ}
  [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
  {m : Brocade S} {c : m.Seal A.D} {U : Set A.D.Stone}
  {reg : Regalia S.Panel} {u : S.Panel → σ → ℝ}
  {i : R.I} {j deg : ℕ}
  {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}

/-- Variant of `Grant.maker`, keeping the cost uniform over all
venues granting this same tariff. -/
theorem uniform_credit [ThriftLaw] (T : Tariff)
    (tr : ∀ n, m.Trade A c n)
    (ar : A.Armed) (dv : d.Valid)
    (h : m.Makes A d c j reg i made)
    (hom : reg.Homog deg)
    (lift : d.Lifts u) (coin : A.D.Coin U)
    (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small) :
    ∃ k, ∀ {B : Scene (orthant σ)} {M : Lab (Option σ)}
      {mode : Seal.Mode} {p : (A.alcove d).Bounty (B.sec mode)}
      {X : BP.Gadget B M},
      Grant mode p X T (fares A d m c U) →
      BP.Credit mode (railPath σ) X
        (some (reg.correction (fun i => duo (u i) 0) (duo 0 (-1)))) k
        (fun Z => p.price i j made Z (A.D.plaques.chip hs)) := by
  have := rig_dense ar
  choose X v w s valid star price earns using fun n => (h u lift U coin hs n).exists
  obtain ⟨t, b, cheap⟩ := ThriftLaw.cheap (U := U) (u := u) tr ar dv hom
  let a (n) : A.Award d := ⟨X n, v n, w n, s n⟩
  have cheap' (n) := cheap n (a n) (price n) (valid n) (star n)
  let z : A.Anthem d (orthant σ).unit t.j :=
    ⟨a, valid, ⟨_, rfl, _, cheap'⟩, fun r n => (earns n _ r).trans (earns 1 _ r).symm⟩
  refine ⟨T.bill t b, fun {_ _ _ p _} g => ?_⟩
  have e (Z) : p.price i j made Z (A.D.plaques.chip hs) = z.inspect (p.stamp Z) :=
    (Ordnance.ChartBook.Stamp.cost_apply ..).trans
      (earns 1 _ (g.pays.trusted Z g.valid.staffed)).symm
  rw [funext e]
  exact (g.score z reg u True 1 price
    (fun n => Ordnance.Award.star_iff.mp (star n)) cheap').maker

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
