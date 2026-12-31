module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Fly
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Salary

/-!
# Recovered bundles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Recovery

open _root_.CategoryTheory DG Lab _root_.Filter Wall
open scoped NNRat

variable {σ : Type} [Finite σ] {I : Type}
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ}
    {A : Scene (orthant σ)} {m : Seal.Mode}
    {U : UFrame I} (b : Bundle U Q)

/-- Eligible flown sample with lift into scalar Ward. -/
structure Bundle.Recovered (f : (A.sec m).C ⟶ b.mixFlat.C) (d : ℕ)
    {G : Graph} (k : G.Map A.seed) (s : ∀ i, G.Dap (b.B i).seed) :
    Prop extends b.Eligible f d where
  fleet : @Till.Fleet _ _ _ _ U b.T (inferInstanceAs (Module ℚ≥0 Q.E)) d
  total : Graph.Dap.Total U.f s
  bare : (Catalog.family U b.flat).Samples s ((A.gen m).pre k) (fun i => (b.B i).gen b.n) f
  revive : ∃ l, b.Revival f l ∧
    (Catalog.family U b.paid).Samples s ((A.gen m).pre k) (fun i => (b.P i).seed) l

abbrev Plays (Q : Counter S σ) {A : Scene (orthant σ)} (P : A.Passbook Q.dir) (d : ℕ) :=
  @Scene.Passbook.Plays _ _ _ _ (inferInstanceAs (Module ℚ≥0 Q.E)) P d

abbrev Replay (Q : Counter S σ) {A : Scene (orthant σ)} (P P' : A.Passbook Q.dir) (d : ℕ) :=
  @Scene.Passbook.Replay _ _ _ _ (inferInstanceAs (Module ℚ≥0 Q.E)) P P' d

theorem replay (Q : Counter S σ) {A : Scene (orthant σ)} (P : A.Passbook Q.dir) (d : ℕ) :
    Replay Q P P d :=
  @Scene.Passbook.replay _ _ _ _ (inferInstanceAs (Module ℚ≥0 Q.E)) P d

open Supply Emission

abbrev Flown {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records)
    {R : Roster} {S' : Wall.Shape R}
    (Q : Counter S' F) (P) (c) (d) :=
  (x.bundle π F m Q P c).Recovered (x.scan π F m c) d
    ((x.clips π F m).forget F.plainHead.eff)
    ((x.clips π F m).lift F.plainHead.eff)

class FlightLaw : Prop where
  recovered {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
      {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
      {H : L → Type} {Z : ∀ i, UFrame (H i)}
      {x : Years K S} {π : (W.bind Z).Reindex U} {F : Face} {m : S.Records}
      {R : Roster} {S' : Wall.Shape R}
      {Q : Counter S' F} {P P' : ∀ i, (x.scenes π F m i).Passbook Q.dir} {d : ℕ} {p s} :
    x.Flying π F m Q P d → x.Choir π p s F m →
    (∀ᶠ i in W.f, Replay Q (P i) (P' i) d) → ∀ c,
      Flown x π F m Q P' c d

end OAI.NumberTheory.Langlands.LatticeModifications.Recovery
