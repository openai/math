module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleSplitting
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.VariableExponents

/-!
# Changes of frame with poles on the active factor

L4 (§9) through Lemma 9.3, common-frame part (not perturbation).
Includes the scaled action itself. Compare prior Firefly.SynchronizedShift
on the mantle; here on the full pad. Using Firefly.Shade etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω I : Type} [Fintype I] [DecidableEq I]

/-- t-tempered. -/
structure Tinted {u : Ultrafilter Ω} (T : LogScale u) (g : Matrix I I (UltraGerm u ℂ)) : Prop where
  unit : IsUnit g
  cost : T.All .mild g
  rev : T.All .mild g⁻¹

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm} (S : Station B t)

/-- Member of the active factor. -/
structure Lit (b : ℝ) (x : ComplexBand B t I) : Prop extends S.Inside x where
  ceiling : x ≤ S.bulb I b

/-- Active face. -/
def ray (b : ℝ) (s : Side) (F : Tape (UltraGerm B.U ℂ) I) : ComplexBand B t I :=
  S.face s F ⊓ S.bulb I b

def Soft (T : LogScale B.U) (m : ℝ) (g : Matrix I I (UltraGerm B.U ℂ)) : Prop :=
  S.K.log.All .sub (T.shade m • g)

variable (I)

/-- Star action (encoded by a total function, whose restriction is
the action). Also computation rule L5 after projection to active. -/
structure Visor (b : ℝ) (T : LogScale B.U)
    (shift : Matrix I I (UltraGerm B.U ℂ) → ComplexBand B t I → ComplexBand B t I) : Prop where
  soft {g : Matrix I I _} (hg : Tinted T g) : ∀ᶠ m in atTop, S.Soft T m g
  recipe {g} (hg : Tinted T g) {m} (h : S.Soft T m g)
    {a} (ha : matrixGerm B.U a = T.shade m • g)
    {x} (hx : S.Lit b x) :
    shift g x = S.bottom I ⊔ x.wire a
  temper {a} (hc : Clear S.K (matrixGerm B.U a)) :
    Tinted T (matrixGerm B.U a) ∧ ∀ ⦃x⦄, S.Lit b x → shift (matrixGerm B.U a) x = x.wire a
  target {g} (hg : Tinted T g) {x} : S.Lit b x → S.Lit b (shift g x)
  mono {g} (hg : Tinted T g) {x y} (hx : S.Lit b x) (hy : S.Lit b y) :
    x ≤ y → shift g x ≤ shift g y
  unit : Tinted T (1 : Matrix I I _) ∧ ∀ ⦃x⦄, S.Lit b x → shift 1 x = x
  mul {g h} (hg : Tinted T g) (hh : Tinted T h) :
    Tinted T (g * h) ∧ ∀ ⦃x⦄, S.Lit b x → shift (g * h) x = shift g (shift h x)
  inv {g} (hg : Tinted T g) :
    Tinted T g⁻¹ ∧ ∀ ⦃x⦄, S.Lit b x → shift g⁻¹ (shift g x) = x
  ray (s) {F : Tape _ I} (hf : Fits S.N F) : S.Lit b (S.ray b s F)
  face (s) {F} (hf : Fits S.N F) {g} (hg : Tinted T g) :
    S.ray b s (push g F) = shift g (S.ray b s F)
  lattice (s) {F G : Tape _ I} (hf : Fits S.N F) (hg : Fits S.N G)
    {g d e} (hc : Tinted T g) (ha : Shows F d g) (hb : Shows G e g) :
    S.ray b s (F ⊓ G) = S.ray b s F ⊓ S.ray b s G ∧
    S.ray b s (F ⊔ G) = S.ray b s F ⊔ S.ray b s G

class MeromorphicFrameLaws : Prop extends Arena.Facts where
  visor [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {S : Station B t} {P σ} (h : S.Ready P σ)
    (I : Type) [Fintype I] [DecidableEq I]
    {b} (hb : S.Calm b) {T} (ht : Pitch S.K b T) :
    ∃ shift, S.Visor I b T shift
  commute [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {S : Station B t} {P σ} (h : S.Ready P σ)
    {I : Type} [Fintype I] [DecidableEq I] {a}
    (hc : Clear S.K (matrixGerm B.U a)) (b) :
    (S.bulb I b).wire a = S.bulb I b ∧ (S.veil I b).wire a = S.veil I b

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Station
