module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Season.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quay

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

/-- Arbitrarily high years of sessions. Thus can board even
simultaneously for any finite list of recipes at this radius pair.
-/
def Convoy (A : Ordnance S) (B : Ordnance T)
    {d : Dial S σ} (d' : Dial T τ) (i : R.I)
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ}
    (g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (p : Freight ((A.usingLabels B.D).alcove d) E.chart f)
    (I : Interval)
    (e : (S.profile i).Aux → ℕ) (e' : (T.profile i).Aux → ℕ)
    (r : ℕ → ℕ) (L : ∀ {a}, Input S i a → Input T i (r a)) :=
  ∀ {a} (t : Years S a A.floor) (t' : Years T (r a) B.floor),
    ∃ s : Season A B d d' i E f g a (r a),
      t ≤ s.left.year ∧ t' ≤ s.right.year ∧ s.left.Boarding p ∧
      ∀ x, s.Compares I e e' x (L x)

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}
    [PlateauAPI R]

namespace Convoy

variable (good : (charged R).Good B) (ga : ((A.usingLabels B.D).alcove d).Scaffold)
    (gb : (B.alcove d').Scaffold) (gc : E.chart.Scaffold)
    (pg : p.Good)
    (a0 : (A.usingLabels B.D).WTReady) (hd : d.Valid)
    (b0 : B.WTReady) (hd' : d'.Valid)
    (w : (B.chamber d').Into E g)
    (ca : Compact (A.usingLabels B.D) d i j e)
    (cb : Compact B d' i j e')

variable [CarryAPI R.toGround] [ReelLegible R] [R.Valid] [ChowPointAPI R.k]
    [ProperCancel (Space R.k)] [Subsingleton R.I] [HomeAPI R]
    (h : Convoy A B d' i g p I e e' r L)
    (move : ∀ {a} (x : Input S i a) z, M (MarkCH.inject B.D.stepRep x z) =
      MarkCH.inject B.D.stepRep (L x) z)

include good ga gb gc pg a0 hd ca cb h move

theorem close (z) :
    E.chart.Close I
      (shipped p i j e z)
      (w.enlarge b0.body hd' (measure B d' i j e' (M z))) := by
  let q := ((Tour.id E.chart).loss I).mkQ
  suffices q ∘ₗ shipped p i j e =
      q ∘ₗ (I.ratio • (w.enlarge b0.body hd' ∘ₗ measure B d' i j e' ∘ₗ M)) from
    (Submodule.Quotient.eq _).mp (DFunLike.congr_fun this z)
  apply MarkCH.inject_ext
  intro a x z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.comp_apply,move]
  obtain ⟨u⟩ := ca.plans x
  obtain ⟨v⟩ := cb.plans (L x)
  obtain ⟨_,l,r,b,c⟩ := h u.year v.year
  exact (Submodule.Quotient.eq _).mpr (Season.close ca ga gc pg good gb a0 hd b0 hd'
    w b (c x) (u := u) (v := v) l r z)

include b0 hd' w
theorem bridge (z) :
    p.Bridge g I
      (measure (A.usingLabels B.D) d i j e z)
      (measure B d' i j e' (M z)) :=
  w.bridge b0.body hd' (ca.shipped ga pg z)
    (close good ga gb gc pg a0 hd b0 hd' w ca cb h move z)

end Convoy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
