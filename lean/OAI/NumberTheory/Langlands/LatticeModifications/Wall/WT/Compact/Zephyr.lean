module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.SeaAir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Captain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Compact.Finale

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open AG Space Lab _root_.CategoryTheory _root_.Filter
open Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

open ChartBook

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

theorem Compact.delivery (h : Compact A d i j e) (sa : (A.alcove d).Scaffold)
    {p : Freight (A.alcove d) b f} (pg : p.Good)
    (C : Canvas A.D)
    {V : Ultrafilter b.Spot}
    (hi : (V : Filter b.Spot) ≤ b.season)
    (capped : ∀ (t : RateTag), t.j = j → ∀ r : ℝ, 0 < r →
      ∃ M, ∀ᶠ s in (V : Filter b.Spot), s.meter.CapAt (rx f.width 1) t r M) :
    ∃ g : MarkCH C.rep (S.profile i).word →ₗ[ℂ] ℂ,
      ∀ {a : ℕ} (x : Input S i a),
        let k := fun v => g (MarkCH.inject C.rep x v)
        Continuous k ∧
        (∀ w, Now V (WT.shipped p i j e (MarkCH.inject A.D.stepRep x w))
          (k (C.embark w))) ∧
        ∀ (u : Plan A d i j e x) {t : RateTag} {r K}, t.j = j → 0 < r →
          u.offer.Rate (A.alcove d) t r K →
          ∀ M, (∀ᶠ s in (V : Filter b.Spot), s.meter.CapAt (rx f.width 1) t r M) →
          ∀ z, ‖k z‖ ≤ K * M * ‖z‖ := by
  obtain ⟨U,w⟩ := pg.breeze hi sa
  have l : Closing j U := by
    refine ⟨w.trans Freight.pool_high, fun t ht r hr => ?_⟩
    obtain ⟨M,b⟩ := capped t ht r hr
    exact ⟨M,(Freight.pool_cap b).filter_mono w⟩
  obtain ⟨g,q⟩ := h.completion l C
  refine ⟨g,fun x => ⟨(q x).2.1, fun v => (h.shipped sa pg _).now hi w ((q x).1 v),?_⟩⟩
  intro u _ _ _ ht hr rate M m
  exact (q x).2.2 u ht hr rate M ((Freight.pool_cap m).filter_mono w)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
