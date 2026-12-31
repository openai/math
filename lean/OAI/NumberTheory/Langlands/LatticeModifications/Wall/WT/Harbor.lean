module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Convoy.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.CompactProof

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open AG Filter Lab Setting Lamp Mint Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
    {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {I : Interval} {r : ℕ → ℕ} {L : ∀ {a}, Input S i a → Input T i (r a)}

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [PlateauAPI R]

/-- Shipping price conclusions. Common recut parameter held fixed.
All input prices at order j, auxiliaries e.
See Shipping for interpretation, including measurement by activation
and uniform refinement costs (Ship of the expanded price).
-/
structure Accord (A : Ordnance S) (B : Ordnance T)
    {d : Dial S σ} (d' : Dial T τ) (i : R.I)
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ}
    (g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (p : Freight ((A.usingLabels B.D).alcove d) E.chart f)
    (I : Interval) (j : ℕ)
    (e : (S.profile i).Aux → ℕ) (e' : (T.profile i).Aux → ℕ)
    (M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word) :
    Prop where
  a0 : (A.usingLabels B.D).WTReady
  b0 : B.WTReady
  hd : d.Valid
  hd' : d'.Valid
  ga : ((A.usingLabels B.D).alcove d).Scaffold
  gb : (B.alcove d').Scaffold
  gc : E.chart.Scaffold
  left : Compact (A.usingLabels B.D) d i j e
  right : Compact B d' i j e'
  w : (B.chamber d').Into E g
  freight : p.Good
  shipped (z) : p.Carries (measure (A.usingLabels B.D) d i j e z) (WT.shipped p i j e z)
  paid (z) : E.chart.Close I
    (WT.shipped p i j e z)
    (w.enlarge b0.body hd' (measure B d' i j e' (M z)))
  bridge (z) : p.Bridge g I
    (measure (A.usingLabels B.D) d i j e z)
    (measure B d' i j e' (M z))

variable {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}

variable [CarryAPI R.toGround] [ReelLegible R] [R.Valid] [ChowPointAPI R.k]
    [ProperCancel (Space R.k)] [Subsingleton R.I] [HomeAPI R]

theorem Convoy.accord (h : Convoy A B d' i g p I e e' r L)
    (a0 : (A.usingLabels B.D).WTReady)
    (b0 : B.WTReady)
    (hd : d.Valid) (hd' : d'.Valid)
    (lo : (charged R).Good (A.usingLabels B.D))
    (hi : (charged R).Good B)
    (ga : ((A.usingLabels B.D).alcove d).Scaffold)
    (gb : (B.alcove d').Scaffold) (gc : E.chart.Scaffold)
    (pg : p.Good)
    (w : (B.chamber d').Into E g)
    (move : ∀ {a} (x : Input S i a) z, M (MarkCH.inject B.D.stepRep x z) =
      MarkCH.inject B.D.stepRep (L x) z) :
    Accord A B d' i g p I j e e' M := by
  have ca : Compact _ _ i j e := compact lo hd ga
  have cb : Compact _ _ i j e' := compact hi hd' gb
  exact ⟨a0,b0,hd,hd',ga,gb,gc,ca,cb,w,pg,ca.shipped ga pg,
    h.close hi ga gb gc pg a0 hd b0 hd' w ca cb move,
    h.bridge hi ga gb gc pg a0 hd b0 hd' w ca cb move⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
