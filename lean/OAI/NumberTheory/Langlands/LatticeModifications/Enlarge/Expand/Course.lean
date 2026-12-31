module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Relay
public import OAI.NumberTheory.Langlands.Stock.Synth
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Promotion interface

Given compatible batteries and sound, fully amplified source stock,
obtain a relay. For assembly in single year.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
  {S : Store} {B : ChartBook S}

section
variable {A : Ac} [Tensor A] {J : PackOn B A}
    {f : TFun A N} (x : Stock.Console f J)

/-- Use e.g. with a rank dress. -/
@[implicit_reducible] def ofConsole : Amplified (J.after f) where
  w := x.w
  amp := x.amp
  dances := x.dances
  unit := x.unit
  full := x.full

theorem sound_ofConsole : (ofConsole x).w.Sound := x.sound
end

variable {L : Ac.{0}} [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
  {T : Store} {D : ChartBook T} {T' : Store} {σ : T.Hom T'}
  {K : PackOn B N} {J : PackOn D L}
  {ρ : S.Hom T} {p : B.Morphism D ρ} {F : TFun N L}
  (U : Amplified K) (V : Packed J σ) (c : K.Transport J p F)

/-- Promotion along an enlargement. -/
theorem promote [U.w.Sound] [Reamp.{0}] [HasDenseExtensions.{0}] :
    Nonempty (Relay U V c) :=
  relay U V c (U.scales_of_transport F V.small c)

variable {U V c}

namespace Relay

theorem sound_pull [U.w.Sound] [V.w.Sound] (R : Relay U V c) : (V.w.pull F).Sound :=
  R.mount.sound_pull

theorem scales_pull (R : Relay U V c) : (V.w.pull F).F.Scales 1 :=
  R.scale.seq_one V.scales

end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
