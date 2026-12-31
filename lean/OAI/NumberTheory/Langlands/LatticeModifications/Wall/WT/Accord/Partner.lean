module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Silent.Snapshot

/-!
# Silent comparison also at continuous weights
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord

open AG Space _root_.Filter Lab Setting Lamp Mint Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [PlateauAPI R] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    {d : Dial S σ} {d' : Dial T τ}
    {i : R.I} {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
    {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {I : Interval} {r : ℕ → ℕ} {L : ∀ {a}, Input S i a → Input T i (r a)}
    {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}

theorem compare_silent (h : Accord A B d' i g p I j e e' M)
    (armed : B.Armed) (C : Canvas B.D)
    (MC : MarkCH C.rep (S.profile i).word →ₗ[ℂ] MarkCH C.rep (T.profile i).word)
    {F : Matinee E.chart} (v : F.Valid) (w : F.Silent)
    (step : ∀ {a} (x : Input S i a) u, M (MarkCH.inject B.D.stepRep x u) =
      MarkCH.inject B.D.stepRep (L x) u)
    (move : ∀ {a} (x : Input S i a) u, MC (MarkCH.inject C.rep x u) =
      MarkCH.inject C.rep (L x) u) (z) :
    broadcast p i j e C v z =
      I.ratio • broadcast (Freight.widen (B.alcove d') E.chart g) i j e' C v (MC z) := by
  obtain ⟨_,s⟩ := h.replay armed C MC (F := fun _ : Unit => F) (fun _ => v) step move z
  rw [(s ()).1, (s ()).2]
  exact w.compare v h.gc (h.montage armed _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord
