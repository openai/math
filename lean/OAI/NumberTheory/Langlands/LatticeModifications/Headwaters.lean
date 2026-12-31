module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pennant
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Flume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# The headwaters

These properties give the specific geometry and ledger supporting
an accepted summit.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall
open scoped Flume

variable [Flume]


variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)}

structure Summit.Waters (σ : Summit t Ω) : Prop where
  sound : σ.Sound
  pos (j) : 0 < t.air.shape.panelDim j
  epoch : Nonempty σ.A.Epoch
  forged : σ.A.Forge
  vetted : σ.F.Vetted
  ledger : σ.L = σ.F.vault
  pennant (i) : (σ.X i).Pennant
  lift (i) : (σ.X i).Lift
  usable : t.D.A.Usable → σ.A.Usable

lemma Summit.Waters.armed {σ : Summit t Ω} (h : σ.Waters) : σ.A.Armed :=
  h.epoch.some.armed

def Sovereign.Headwaters (b : Sovereign) := b.Every fun σ => σ.Waters

end OAI.NumberTheory.Langlands.LatticeModifications
