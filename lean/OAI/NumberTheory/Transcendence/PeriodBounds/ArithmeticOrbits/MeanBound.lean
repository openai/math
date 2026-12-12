module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.WeightedSpread
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Transport
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.ActionTransport

/-!
# The mean order bound at packet level

*Arithmetic estimates* §7.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix MarkedSystems FlagInterpolation ReturnBounds

variable {H Z : Hall} {I : Type} [DecidableEq I] [Fintype I]

def depth (ε k : ℝ) := ⌊ε * Real.logb 2 k⌋₊

/-- A basis modulo 2^m and its orbit. -/
structure ResidueOrbitLabel (ρ : Z.Anchor → GL I ℤ_[2]) (m : ℕ) where
  M : Dart Z
  base : M.I
  label : M.I ↪ GL I (ZMod (2 ^ m))
  label_act (p i) : label (M.act p i) =
    GeneralLinearGroup.map (PadicInt.toZModPow m) (ρ p) * label i

structure ResidueLabelExistence : Prop where
  exists_residueLabel {Z : Hall} {I : Type} [DecidableEq I] [Fintype I]
    (ρ : Z.Anchor → GL I ℤ_[2]) (m : ℕ) (action : Action ρ) (b : GL I (ZMod (2 ^ m))) :
    ∃ u : ResidueOrbitLabel ρ m, u.label u.base = b
  bound {Z : Hall} {I : Type} [DecidableEq I] [Fintype I]
    {ρ : Z.Anchor → GL I ℤ_[2]} {m : ℕ} (u : ResidueOrbitLabel ρ m) :
    Nat.card u.M.I ≤ 2 ^ (m * (Fintype.card I)^2)

/-- Packets for chosen translates (possibly thinned; possibly taken on
a number field extension). -/
structure Packets {J : Type} (s : Slip H) {M : Dart s.Z} (C : EtaleActionCover M)
    (c : Catch s.Z C.T) (tag : J → M.I) where
  E : IntermediateField ℚ ℂ
  [finite : FiniteDimensional ℚ E]
  le : c.D ≤ E
  P (i : J) : Set (E →+* ℂ)
  nonempty (i : J) : (P i).Nonempty
  z (i : J) : P i → s.port.disk
  arrives (i : J) (w : P i) :
    ((w.val.comp (IntermediateField.inclusion le).toRingHom).comp c.point) =
      C.sectionAt s.port (tag i) (z i w)

attribute [instance] Packets.finite

namespace Packets
variable {J : Type} {s : Slip H} {M : Dart s.Z} {C : EtaleActionCover M} {c : Catch s.Z C.T}
  {tag : J → M.I}

def mass (p : Packets s C c tag) (i : J) : ℝ :=
  embMass p.E (p.P i)

def Full (p : Packets s C c tag) : Prop :=
  ∀ i, p.P i =
    {φ | φ.comp (IntermediateField.inclusion p.le).toRingHom ∈
      c.packet s.port.disk (C.sectionAt s.port (tag i))}

def Cost {τ : Type} [Fintype τ] (p : Packets s C c tag) (g : τ → H.A) (k B : ℝ) : Prop :=
  ∀ i, 1 + c.ht (s.pass.ψ ∘ g) + Real.log k ≤ p.mass i * B

end Packets

structure PacketSupply : Prop where
  all {J : Type} {H : Hall} (s : Slip H) {M : Dart s.Z} (C : EtaleActionCover M) (c : Catch s.Z C.T)
    (tag : J → M.I)
    (returns : c.Returns s.port.disk (s.Z.loc ∘ s.port.mark)) :
    (∀ p : Packets s C c tag, p.Full → ∀ i, c.δ ≤ p.mass i) ∧
    ∀ (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E], c.D ≤ E →
      ∃ p : Packets s C c tag, p.E = E ∧ p.Full

def ResidueOrbitLabel.tags {q : ℕ} {ρ : Z.Anchor → GL I ℤ_[2]} {m : ℕ}
    (u : ResidueOrbitLabel ρ m) (g : Fin q → Z.Anchor) : Option (Fin q) → u.M.I
  | none => u.base
  | some i => u.M.act (g i) u.base

structure Race (ρ : H.Anchor →* GL I ℤ_[2]) (s : Slip H) (r : Reed I) (m : ℕ) where
  g : Fin r.q → s.Z.Anchor
  u : ResidueOrbitLabel (pullbackRep ρ s.pass) m
  C : EtaleActionCover u.M
  c : Catch s.Z C.T
  receive : Packets s C c (u.tags g)

namespace Race
variable {ρ : H.Anchor →* GL I ℤ_[2]} {s : Slip H} {r : Reed I} {m : ℕ}

def Starts (t : Race ρ s r m) : Prop :=
  r.Chosen (arithmetic ρ s.pass) (reach ρ s.pass ∘ t.g)

abbrev Site (t : Race ρ s r m) : Type :=
  Σ i, t.receive.P i

def mark (t : Race ρ s r m) (w : t.Site) : H.Mark :=
  s.mark (t.receive.z w.1 w.2)

end Race

structure MovingPacketSequence {ρ : H.Anchor →* GL I ℤ_[2]} {s : ℕ → Slip H} {r : ℕ → Reed I}
    {k : ℕ → ℝ} {ε : ℝ} (t : ∀ n, Race ρ (s n) (r n) (depth ε (k n))) (α : ℝ) : Prop where
  positive : 0 < ε
  grows : Tendsto k atTop atTop
  closing : Closing s
  starts : ∀ᶠ n in atTop, (t n).Starts
  cost : ∃ (τ : Type) (_ : Fintype τ) (g : τ → H.A),
    Algebra.adjoin H.E (Set.range g) = ⊤ ∧
      ∀ᶠ n in atTop, (t n).receive.Cost g (k n) (k n ^ α)

structure MovingCost : Prop where
  estimate {H : Hall} {I : Type} [DecidableEq I] [Fintype I]
    {ρ : H.Anchor →* GL I ℤ_[2]} {s : Slip H} {r : Reed I} {ε k : ℝ}
    (he : 0 ≤ ε) (hk : 1 ≤ k)
    (t : Race ρ s r (depth ε k))
    (returns : t.c.Returns s.port.disk (s.Z.loc ∘ s.port.mark))
    (full : t.receive.Full)
    {τ : Type} [Fintype τ] (g : τ → H.A) (α₀ : ℝ)
    (cheap : FineCost k α₀ (Module.finrank s.Z.A t.C.T) (t.c.ht (s.pass.ψ ∘ g)) t.c.δ) :
    t.receive.Cost g k (k ^ (α₀ + ε * (Fintype.card I)^2))

structure SampleRatioBound (η : ℝ → ℝ) (ρ : H.Anchor →* GL I ℤ_[2])
    (X : H.Mark → Groups.MHS I) (F : H.Mark → Tape ℂ I) : Prop where
  mean {s : ℕ → Slip H} {k : ℕ → ℝ} {α lo hi : ℝ} (span : Span α lo hi)
    {r : ℕ → Reed I} (plays : Plays k r (fun n => arithmetic ρ (s n).pass))
    {ε : ℝ} (t : ∀ n, Race ρ (s n) (r n) (depth ε (k n))) (racing : MovingPacketSequence t α)
    {J : ∀ n, (t n).Site → Tape ℂ I}
    {a : ℕ} (sites : Sites X F (fun n => (t n).mark) J k lo a r) :
      ∀ᶠ n in atTop, ∃ w, ((r n).h (J n ⟨none,w⟩) : ℝ) / (r n).q ≤ ceiling η hi a

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
