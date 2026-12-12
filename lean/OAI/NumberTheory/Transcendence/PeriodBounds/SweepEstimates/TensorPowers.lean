module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Approximation


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open CuspComparison CuspComparison.Noon CuspComparison.Lamp OAI.NumberTheory.Transcendence.Schanuel Circuit CAT SurfaceMetric
open scoped UpperHalfPlane Alphabet

namespace Wind

variable [OriginalSpaceLaws] [Digit]

/-- Spectator register, spectator state and comparison field. -/
structure Pack (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (X : Type) [Alphabet X] where
  B : Reel F.sea.Reg
  y : F.room B
  song : ℍ → F.room (F.old X ◇ B)

variable {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] {n : ℕ}
variable {X Y : Type} [Alphabet X] [Alphabet Y] {I I' : Type} [Finite I] [Finite I']

abbrev Pack.hall (p : Pack F X) := F.room (F.old X ◇ p.B)
def Pack.enter (p : Pack F X) (x : F.A X) : p.hall := F.R.embed x ⊠ p.y

def Pack.map (p : Pack F X) (e : X ≃ Y) : Pack F Y :=
  ⟨p.B, p.y, fun z => run (F.oldMap e ⨷ idG) (p.song z)⟩

def Pack.pair (p : Pack F X) (q : Pack F Y) : Pack F (X × Y) :=
  ⟨p.B ◇ q.B, p.y ⊠ q.y, fun z => run (weaveG ⨟ F.oldZip X Y ⨷ idG) (p.song z ⊠ q.song z)⟩

abbrev labels (n : ℕ) (I : Type) [Finite I] := PeriodBounds.box (I × Bool) n

def renamed (n : ℕ) (e : I ≃ I') : labels n I ≃ labels n I' :=
  ((radial n).relabel (e.prodCongr (Equiv.refl Bool))).toEquiv

def linked (n : ℕ) (I I' : Type) [Finite I] [Finite I'] :
    labels n I × labels n I' ≃ labels n (I ⊕ I') :=
  ((radial n).divide.symm.toEquiv).trans
    ((radial n).relabel (Equiv.sumProdDistrib I I' Bool).symm).toEquiv

/-- A pack made by tensor repetition across pairs. -/
inductive Power (single : Pack F (labels n Unit)) :
      {I : Type} → [Finite I] → Pack F (labels n I) → Prop
  | unit : Power single single
  | rename {I I' : Type} [Finite I] [Finite I'] {p : Pack F (labels n I)}
      (e : I ≃ I') : Power single p → Power single (p.map (renamed n e))
  | tensor {I I' : Type} [Finite I] [Finite I']
      {p : Pack F (labels n I)} {q : Pack F (labels n I')} :
      Power single p → Power single q → Power single ((p.pair q).map (linked n I I'))

variable (F) in
def single [F.Admit Bool] (l : ThetaGates.Level) [Alphabet l.S] [Alphabet l.A]
    (ψ : ℍ → Lamp.box F l) (e : labels n Unit ≃ l.S) : Pack F (labels n Unit) :=
  Pack.map ⟨_, F.tile Bool 1 1 ⊠ F.beam l.A 0, fun z => run assocG (ψ z)⟩ e.symm

variable {R : LevelThreeModel}

/-- The desired monodromy on this pack; field admissible. -/
structure Formed (hc : Coast R.g R.p) (p : Pack F (labels n I))
    (σ : deck R.p →* (p.hall ≃ᵢ p.hall)) : Prop where
  iso : Isometry p.enter
  wet : WMap p.enter
  mon (γ x) : σ γ x = run (F.oldMap ((R.mon_rep I).labels (.radius n) γ) ⨷ idG) x
  intertwine (γ x) : p.enter (bandRep F.A R I n γ x) = σ γ (p.enter x)
  tame : (Expo.shore R.g hc).Tame σ p.song

/-- This pack as a finite-monodromy comparison. -/
def Formed.chorus {hc} {p : Pack F (labels n I)} {σ}
    (h : Formed (R := R) hc p σ) : JointEstimates R hc F.A I n where
  X := p.hall
  enter := p.enter
  iso := h.iso
  wet := h.wet
  mon := σ
  intertwine := h.intertwine
  field := p.song
  tame := h.tame

end Wind
open Wind ThetaGates

structure WoodwindClaim : Prop where
  exists_power [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    {n : ℕ} (p₀ : Pack F (labels n Unit))
    (I : Type) [Finite I] [Nonempty I] :
    ∃ p : Pack F (labels n I), Power p₀ p
  repeat_pack [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.Admit Bool]
    {n : ℕ} {P : ℕ} {l : Level} [Alphabet l.S] [Alphabet l.A] [Alphabet l.F]
    (e : labels n Unit ≃ l.S) (he : DigitCoordinates P l (.radius n) e)
    {j : ℕ} (sail : FieldTransportData F l j)
    {R : LevelThreeModel} {hc : Coast R.g R.p} {r : Roof R.p} {b t J} {s : Start F l j r b t J}
    {p : Landing hc s} (land : DescendedField p)
    {a : ComplexState F.A .unit Unit} {K : Set ℍ} {ε : ℝ}
    (close : ∀ z ∈ K, dist (psi p z) (stage F l e (plume a z n)) ^ 2 ≤ ε)
    {I : Type} [Finite I] {q : Pack F (labels n I)} (pw : Power (single F l (psi p) e) q) :
    (∃ σ, Formed hc q σ) ∧ (Expo.shore R.g hc).cash q.song ≤ Nat.card I * (J + 1/F.k) ∧
      ∀ z ∈ K, dist (q.enter ((constellation I a z).rho n)) (q.song z) ^ 2 ≤ Nat.card I * ε

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
