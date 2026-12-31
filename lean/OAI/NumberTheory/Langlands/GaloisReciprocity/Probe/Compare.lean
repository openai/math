module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Comparison
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Wiring
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SpotlightDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Traverse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Fuse
import OAI.Probability.Langlands.Cov.TangentLimit

/-!
# Comparison from spotlight
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Probability.Langlands

open BlochKato Vent

variable [PeriodRings] [Annuli.Pricer] [Wiring]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [PrintFactory K] [Cal.Hearing] [Ventilation]

theorem comparison
    {O : Origins K} {R : Roll K} {E : Param K → EulerData ℚ}
    (hp : R.Play E) (hs : Spotlight O R) :
    Comparison K E where
  compare {ℓ} _ {ι S d} hd {P} matched := by
    classical
    obtain ⟨A,hA,wire⟩ := Wiring.exists_wire hd
    obtain ⟨D,σ,_,isom,range,make⟩ := PrintFactory.make d P hd.toBasic matched A hA
    obtain ⟨w,hw,t,mark⟩ := wire D.K σ isom range
    refine ⟨t, fun m hm hz => ?_⟩
    obtain ⟨X,h,_,_,realizes⟩ := make w hw m hm.basic ⊥ ∅ O
    obtain ⟨T,ht,b⟩ := hs X.C realizes D h.quality
    exact h.traverse hd.toBasic hm.basic hz Cov.tendsto_dist_exp_div hp ht
      (h.fuse hd.toBasic hm.good (mark m hm) ht b)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
