module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.GlowPlay
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Ventilation
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Defs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Beamline

/-!
# Traversing from brightness to a probe spectrum bound
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

open Probability.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open BlochKato Cal Cov EN Vent LinearAlgebra.Langlands.MatrixTape Assay _root_.Filter TimeGroup
open scoped Topology RealInnerProductSpace

theorem Sound.traverse [MeasurableSpace K] [BorelSpace K] [DecidableEq (Shape d.size)]
    [Hearing] [Ventilation]
    (h : X.Sound P w m) (hd : d.Basic) (hm : m.Basic) (hz : d.Centered P m)
    (ht : TangentLaw (Shape d.size))
    {R : Roll K} {E : Param K → EulerData ℚ} (hp : R.Play E)
    {T : Theater X.C R} (hg : T.Good D 1)
    {cap : ℝ}
    (hb : ∀ k, 0 < k → ∃ s, X.Bright w m (T k) s ∧ -cap ≤ (T k).pay ⟨s, 0⟩) :
    ∃ q, Spectrum E (d.theta P m) m.corr q ∧ q ≤ cap := by
  obtain ⟨I, U, k, pick, c, hc⟩ := hg.acquire (h.pack_valid hd)
  have hev := hc.wide.eventually (eventually_gt_atTop 0)
  choose! s hs hpays using hb
  have hs' : ∀ᶠ i in U.f, X.Bright w m (T (k i)) (s (k i)) :=
    hev.mono fun _ hi => hs _ hi
  have shaped := Sound.beamline ht hc h hm (fun _ => hg.fine _) hs'
  let b := stdOrthonormalBasis ℝ (Herm (Shape d.size))
  obtain ⟨f, hf, hH, hV, hspec⟩ := h.play hd hm hz hp b
  refine ⟨_, hspec, Ventilation.bound shaped b f ?_ hH hV ?_⟩
  · exact fun i j z => hf j (X.C.blur (k i) z)
  · exact hev.mono fun _ hi => hpays _ hi

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
