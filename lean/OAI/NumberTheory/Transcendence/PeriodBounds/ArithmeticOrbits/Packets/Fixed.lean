module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.MeanBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.PointSheets

/-!
# Fixed packets

Lexical preparation in *Arithmetic estimates* §7 at a fixed point over a fixed number
field. Allow a specialization to such a point in a larger spreading too.

Credits throughout (see Parcels).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Tune

open Filter MarkedSystems ReturnBounds Matrix

variable {H Z : Hall}

abbrev Spot (Z : Hall) := Function.Surjective (algebraMap Z.E Z.A)

/-- A point slip. -/
structure Fixed (s : Slip H) : Prop where
  point : Spot s.Z
  pointed : s.pass.Pointed

def Normal {T : Type} [CommRing T] [Algebra Z.A T] (c : Catch Z T) : Prop :=
  c.δ = 1 / (Module.finrank ℚ c.D : ℝ)

/-- Exactly what happens to a closed point on the cover in the point case. -/
structure Arrives (s : Slip H)
    {T : Type} [CommRing T] [Algebra s.Z.A T] (c : Catch s.Z T) : Prop where
  iso : Function.Bijective c.point
  degree : Module.finrank ℚ c.D = Module.finrank ℚ s.Z.E * Module.finrank s.Z.A T
  ht {τ : Type} [Fintype τ] (g : τ → H.A) :
    c.ht (s.pass.ψ ∘ g) = Arith.affineHeight (H.a ∘ g)
  returns (h : Normal c) : c.Returns s.port.disk (s.Z.loc ∘ s.port.mark)

structure Recorded (s : Slip H)
    {M : Dart s.Z} (C : EtaleActionCover M) (c : Catch s.Z C.T) : Prop where
  packet (i : M.I) :
    let P := c.packet s.port.disk (C.sectionAt s.port i)
    P.ncard = 1 ∧ P = {w | w.comp c.point = (C.fiber s.Z.zero i).toRingHom}
  mass {J : Type} {tag : J → M.I}
    (p : Packets s C c tag) (full : p.Full) (i : J) :
    p.mass i = 1 / (Module.finrank ℚ s.Z.E * (Nat.card M.I : ℝ))

structure ConstantPointData (s : Slip H) : Prop where
  mark (z) : s.mark z = H.zero
  closes : Closing (fun _ => s)
  closed (T : Type) [CommRing T] [Algebra s.Z.A T] [Module.Finite s.Z.A T] [IsDomain T] :
    let represents := fun (c : Catch s.Z T) (x : T →+* ℂ) =>
      c.D.val.toRingHom.comp c.point = x
    (∃ c : Catch s.Z T, Normal c) ∧
    (∀ x : Sol s.Z.a.toRingHom T, ∃ c, Normal c ∧ represents c x.toRingHom) ∧
    (∀ c : Catch s.Z T, Arrives s c)
  records {M : Dart s.Z} (C : EtaleActionCover M) (c : Catch s.Z C.T) : Recorded s C c
  bound {I : Type} [DecidableEq I] [Fintype I]
    {ρ : H.Anchor →* GL I ℤ_[2]} {r : Reed I} {m : ℕ}
    (t : Race ρ s r m) (full : t.receive.Full) (i) :
    1 / (Module.finrank ℚ s.Z.E * (2 : ℝ) ^ (m * (Fintype.card I)^2)) ≤ t.receive.mass i
  cost {I : Type} [DecidableEq I] [Fintype I]
    {τ : Type} [Fintype τ] (g : τ → H.A)
    {ε α : ℝ} (he : 0 ≤ ε) (lt : ε * (Fintype.card I)^2 < α) :
    ∀ᶠ k in (atTop : Filter ℝ), ∀ {ρ : H.Anchor →* GL I ℤ_[2]} {r : Reed I}
      (t : Race ρ s r (depth ε k)), t.receive.Full → t.receive.Cost g k (k ^ α)

structure FixedPackets : Prop where
  point {Z : Hall} (h : Spot Z) :
    Subsingleton Z.Pt ∧ Subsingleton Z.Mark
  life {H : Hall} {s : Slip H} (h : Fixed s) : ConstantPointData s
  spread {H : Hall} {Z : Hall} (h : Spot Z)
    (mem : ∀ x, H.a x ∈ Z.E) :
    ∃ f : Pass Z H, f.Pointed
  nf (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ Z : Hall, Spot Z ∧ Z.E = E

/-- Choice of packets. -/
def ChoosingPackets : Prop :=
  ResidueLabelExistence ∧ PacketSupply ∧ MovingCost ∧ FixedPackets

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Tune
