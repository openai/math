module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Width
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.WeightRecut

/-!
# Commercial comparison across a recut

Take both chambers' finite measurements wholesale on tours.
This includes any finite refinement where payments can be brought
compatibly to joint rigs. The joint discrepancy is global vertical.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Almanac

open AG AG.Space Ordnance

variable {R : Roster} {S T : Shape R}
    [ChowBM R.k] [Biv (Space R.k)]
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    {p : Almanac R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    {dA : Dial S σ} {dB : Dial T τ}
    {i : R.I} {j : ℕ} {eA : (S.profile i).Aux → ℕ} {eB : (T.profile i).Aux → ℕ}
    {c : A.ChartBook ρ} {f : Chord (B.usingLabels A.D) τ A ρ}
    {g : (σ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {s : Interval} {r : ℕ → ℕ} {L : ∀ a, Input T i a → Input S i (r a)}

namespace Recut

variable (h : p.Recut A B dA dB i j eA eB c f g s r L)
    (goodA : p.Good A) (goodB : p.Good (B.usingLabels A.D))
    (hdA : dA.Valid) (hdB : dB.Valid)

include h goodA goodB hdA hdB

theorem tally_tour
    (ha : (A.alcove dA).Scaffold) (hb : ((B.usingLabels A.D).alcove dB).Scaffold) (hc : c.Scaffold)
    {M : MarkCH A.D.stepRep (T.profile i).word →ₗ[ℂ] MarkCH A.D.stepRep (S.profile i).word}
    (mix : ∀ a x m, M (MarkCH.inject A.D.stepRep x m) = MarkCH.inject A.D.stepRep (L a x) m)
    {ι : Type*} {l : Filter ι} {low : Tour l ((B.usingLabels A.D).alcove dB)}
    {high : Tour l (A.alcove dA)} {peak : Tour l c}
    (lo : low.To peak f) (hi : high.To peak (.plain _ g))
    (z) :
    low.take (tally dB (p.sign (B.usingLabels A.D) dB i j eB) z) -
      s.ratio • high.take (tally dA (p.sign A dA i j eA) (M z)) ∈ peak.loss s := by
  let lowM : MarkCH A.D.stepRep (T.profile i).word →ₗ[ℂ] _ :=
    low.take ∘ₗ tally dB (p.sign (B.usingLabels A.D) dB i j eB)
  let hiM := s.ratio • (high.take ∘ₗ tally dA (p.sign A dA i j eA) ∘ₗ M)
  suffices e : (peak.loss s).mkQ.comp lowM = (peak.loss s).mkQ.comp hiM by
    exact (Submodule.Quotient.eq _).mp (DFunLike.congr_fun e z)
  apply MarkCH.inject_ext
  intro a x w
  apply (Submodule.Quotient.eq _).mpr
  have loR := goodB.room _ hdB i j eB
  have hiR := goodA.room _ hdA i j eA
  obtain ⟨u,hu,-⟩ := loR.supply x
  obtain ⟨v,hv,-⟩ := hiR.supply (L a x)
  simp only [lowM, hiM, LinearMap.comp_apply, LinearMap.smul_apply,mix]
  erw [loR.tallies hb x hu,hiR.tallies ha _ hv]
  exact (h a x u v hu hv).loss hc hb ha (loR.valid x _ hu) (hiR.valid _ _ hv)
    (loR.fine hu) (hiR.fine hv) lo hi w

end Recut
end WT.Almanac
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
