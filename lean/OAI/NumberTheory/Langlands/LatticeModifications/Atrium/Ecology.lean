module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
public import OAI.NumberTheory.Langlands.LatticeModifications.Torque
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw

/-!
# Winter for every actual fleet

Frost code is chosen once for the field setup and census.
Neither an excellent palace nor an equation between worlds is
needed to specify it. When feasible it works even for arbitrary
fleets with the hypotheses of the bountiful census lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith FieldSetup.Scope
variable {F : Type} [Field F] [NumberField F]
variable [GenericKit.{0}] [VelocityKit.{0}]

namespace Atrium

variable (S : FieldSetup F) (c : Census)

/-- One code works for the whole census. -/
def WholeWinter (ω : FrostCode S.clock.totalDim) : Prop :=
  ∀ {p : Nat.Primes} {l : S.Scope p} {K : LabelKit} {R : RateAtlas K} (H : Fleet R p),
    S.Strong p → H.Rigorous → H.SweepLaw.{0} →
    H.Winter Quake.InSeason (c.emblem l) ω

omit [GenericKit.{0}] [VelocityKit.{0}] in
theorem nonempty_code (d : ℕ) : Nonempty (FrostCode d) :=
  let a : Kiln.Dial := ⟨d + 1, Nat.succ_pos d, fun _ => 1, fun _ => one_pos,
    fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ _ _ _ _ => one_pos, 0, 0⟩
  ⟨⟨fun _ => id, fun _ _ h => h, fun _ => a, fun _ => rfl⟩⟩

def code : FrostCode S.clock.totalDim :=
  haveI := nonempty_code S.clock.totalDim
  Classical.epsilon (WholeWinter S c)

theorem code_spec (h : ∃ ω, WholeWinter S c ω) : WholeWinter S c (code S c) :=
  Classical.epsilon_spec h

variable {S}
variable [HaveSun] [Wires.ExtensionKit.{0, 0}]

abbrev frost (_W : Atrium S) (c : Census) : FrostCode S.clock.totalDim := code S c

/-- Era economy on actual fleets and outposts. -/
structure Ecology (W : Atrium S) (c : Census) : Prop where
  winter (p) (hp : S.Strong p) (l : S.Scope p) :
    (W.fleet p).Winter Quake.InSeason (c.emblem l) (W.frost c)
  income {o l} : W.good o l → o.Income l
  torque {o l} : W.good o l → o.Torque l

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
