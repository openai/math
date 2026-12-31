module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Flight
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ripens
import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Bundle.Draw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.Valid.ClipFits

/-! # Passbooks flying on a choir -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply _root_.Filter Wall Lab Recovery
open scoped NNRat

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {x : Years K S} {π : (W.bind Z).Reindex U} {F : Face} {m : S.Records}
    {R : Roster} {S' : Wall.Shape R}
    {Q : Counter S' F} {P P' : ∀ i, (x.scenes π F m i).Passbook Q.dir}
    {d : ℕ}
    {p : x.Buttons} {s : ℕ → ℕ}
    [AlbumLaw]
    [BookLaw] [Price.InitialAPI] [SealLaw]

theorem recover_of_ripe (ripe : Scene.Ripens W (x.sheaves π F m) P)
    (h : x.Choir π p s F m)
    (q : Q.Healthy) (g₀ : ∀ᶠ i in W.f, Plays Q (P i) d)
    (r : ∀ᶠ i in W.f, Replay Q (P i) (P' i) d)
    (c : Seal.Mode) :
    Flown x π F m Q P' c d := by
  let : Module ℚ≥0 Q.dir.desk.E := inferInstanceAs (Module ℚ≥0 Q.E)
  have a := AlbumLaw.archive c h
  obtain ⟨v,f⟩ := AlbumLaw.ready c h.full
  have g := h.rows.mono fun _ u => AlbumLaw.ready c u
  have k := a.passport
  have p₀ : ∀ᶠ i in W.f, Plays Q (P' i) d := (r.and g₀).mono fun _ y => y.1.plays y.2
  have crew : Venue.Crew W (x.bundle π F m Q P' c).flat :=
    ⟨h.ci, inferInstanceAs (Finite ↥F), _, g.mono fun _ y => y.2⟩
  have i : (x.bundle π F m Q P' c).Intact (x.scan π F m c) d :=
    ⟨q, crew, g.mono (fun _ y => y.1), p₀.mono (fun _ y => y.2 c),
      fun _ hy => (k.open_quotes hy).shows f crew.mix.bench hy hy⟩
  have t := a.valid.total F.plainHead.eff
  refine Bundle.draw i v ⟨inferInstance, h.ci, p₀.mono fun _ y => y.1⟩ a.dense t a.samples ?_
  intro z
  obtain ⟨j,fits⟩ := a.valid.fits _ F z
  obtain ⟨k,_,u,v⟩ := ripe j
  refine ⟨k,_,u,?_⟩
  filter_upwards [r, v, fits, t.ok z] with i p w f h
  exact (p.vests _ (w _ (f h))).iso
    (((x.clips π F m).lift F.plainHead.eff i).iso (P' i).seed z h).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
