module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.ShadowPlan

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B C : Ordnance S}

open WT Lamp

variable {σ τ : Type} [Finite σ] [Finite τ] {d : Dial S σ} {w : Dial S τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    {e : ℕ+} {X : (A.usingLabels B.D).Rig} {Y : B.Rig}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R] {i : R.I} {j : ℕ} {k : (S.profile i).Aux → ℕ}
    {rad : ℕ} {W : Input S i rad}
    {u : Plan (A.usingLabels B.D) d i j k W}
    {P : B.D.Batch} {K : Finset ℤ} {v : ℤ}
    [LandAPI S] [ChartedAPI R.k] [ScanAPI R]

lemma ShadowPlan.square (r : ShadowPlan B e w f u)
    (p : Passage e X Y)
    (a : (A.usingLabels B.D).Body) (b : B.Body)
    (m : u.Play P K v X) (n : r.plan.Play P K v Y) (t) :
    (Relay.arrow a (m.act t)).trans p.toRelay = r.gem.relay.trans (Relay.arrow b (n.act t)) :=
  p.square a b r.gem (u.year.2.1.reed_valid _ _) (m.reads t) (n.reads t)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
