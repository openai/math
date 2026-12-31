module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PlaysLaw.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.PayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.FlyEligible
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.FlockRipens

/-! # Choir recovers backlit claims -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery

open Emission _root_.Filter Wall Lab

theorem fly [AlbumLaw] [BookLaw] [Price.InitialAPI] [SealLaw]
    [Teller.PlaysLaw] [Counter.PayAPI] : FlightLaw := by
  constructor
  intro K _ _ I L S U W H Z x π F m R S' Q P P' d p s f h
  have k : x.Flock π F m Q P := ⟨d,f⟩
  have ok : ∀ᶠ i in W.f, Q.Healthy ∧ Plays Q (P i) d := by
    obtain ⟨_,_,a⟩ := f
    refine a.mono fun _ v => ?_
    obtain ⟨_,_,w,e⟩ := v
    obtain ⟨_,_,b,rfl⟩ := w.fits
    rw [e]
    exact ⟨b.healthy,Teller.PlaysLaw.plays b⟩
  exact Years.recover_of_ripe (k.ripens h.full.choose_spec.bright) h
    ok.exists.choose_spec.1 (ok.mono fun _ => And.right)

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery
