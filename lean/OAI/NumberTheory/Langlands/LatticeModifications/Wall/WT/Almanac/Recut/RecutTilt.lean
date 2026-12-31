module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac.WeightRecut

/-!
# Price tilting from finite comparison
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Almanac

open AG AG.Space Ordnance

variable {R : Roster} {S T : Shape R}
    [ChowBM R.k] [Biv (Space R.k)]
    [R.Valid] [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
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

lemma compares (C : Canvas A.D)
    {M : MarkCH C.rep (T.profile i).word →ₗ[ℂ] MarkCH C.rep (S.profile i).word}
    (mix : ∀ a x m, M (MarkCH.inject C.rep x m) = MarkCH.inject C.rep (L a x) m)
    {μ ν ω a k}
    (t : ((B.usingLabels A.D).alcove dB).Trusted μ)
    (u : (A.alcove dA).Trusted ν)
    (l : s.Listener ω)
    (up : ((B.usingLabels A.D).alcove dB).FromBelow c f.call f.width a μ ω)
    (vp : (A.alcove dA).FromBelow c Eq g k ν ω)
    (z) :
    a * strike (A := B.usingLabels A.D) C (p.sign (B.usingLabels A.D) dB i j eB) μ z =
      s.ratio * k * strike C (p.sign A dA i j eA) ν (M z) :=
  (goodB.room dB hdB i j eB).compare B A (goodA.room dA hdA i j eA) C
    (f := f) (g := (.plain _ g)) t u l up vp
    (fun a x => ⟨r a, L a x, mix a x, h a x⟩) z

lemma tilt
    {M : MarkCH A.D.wtRep (T.profile i).word →ₗ[ℂ] MarkCH A.D.wtRep (S.profile i).word}
    (mix : ∀ a x m, M (MarkCH.inject A.D.wtRep x m) = MarkCH.inject A.D.wtRep (L a x) m) :
    letI := p.program
    WTProgram.Tilt A B dA dB i j eA eB c f g s M := by
  let := p.program
  intro μ ν ω a k t u l up vp z
  exact h.compares goodA goodB hdA hdB (.smooth _) mix t u l up vp z

end Recut
end WT.Almanac
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
