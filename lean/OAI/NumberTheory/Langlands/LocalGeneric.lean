module

public import OAI.NumberTheory.Langlands.LocalCore
public import OAI.NumberTheory.Langlands.Bundle
public import OAI.NumberTheory.Langlands.Serre.AbelDefs

/-!
# Local generic fiber (interface)

`GenericKit` packages the theorem constructing generic fibers for formal local bundles.
See Paper 1, §4.2.

Assume `[GenericKit]`, `C : Ac`, `[Abel C] [TauDepth C] [Measured C] [LengthComplete C]`.

* `FG C` is the generic category. `gen C : AF (FB C) (FG C)` the localization.
* `len (FG C)` is ordinary rank. With `[LocalCore C]`,
  `genLen e` is evaluated rank.
* Objects match on the nose: for `X : FG C`, `FG.rep X` the underlying formal bundle.
  Inverse by definitional equality. The categories' object types `FB C`, `FG C`
  are also defeq (at default transparency), but one should avoid referring to that;
  use `gen C`, `FG.rep`.
* The functor preserves binary biproduct and zero strictly.
* Over a category with a `TailTensor` we will also have exact symmetric tensor on
  `FG C`, and `gen C` preserving it strictly (separate files).

The solution without tensors already applies to the non-regular setting
(e.g. limit without profile moderation; there is no `LocalCore` hypothesis in
the basic construction).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac Topology
open MeasureTheory Filter

universe u

/-- Initial data of a generic category. -/
structure GenericSeedData (C : Ac) [Abel C] [TauDepth C] [Measured C] where
  d : Serre.Data (FB C)
  [abel : Abel d.cat]
  [measured : Measured d.cat]
  faithful {A B : FB C} : Function.Injective (d.F.map (X := A) (Y := B))
  strict_short {A B Z : FB C} {f : Mor A B} {g : Mor B Z} : StrictShort f g →
    ShortExactA (d.F.map f) (d.F.map g)
  strict_mono {A B : FB C} {f : Mor A B} : f.StrictMono → (d.F.map f).Monic
  strict_epi {A B : FB C} {f : Mor A B} : f.StrictEpi → (d.F.map f).Epic
  lift_cut {B : FB C} (S : Sb (d.F B)) :
    ∃ (A Z : FB C) (f : Mor A B) (g : Mor B Z),
      StrictShort f g ∧ (d.F.map f).range = S
  len_obj (B : FB C) : len d.cat (d.F B) = len C (win 1 B)
  tends {A B : FB C} (f : Mor A B) :
    Tendsto (fun t => (len C).rk ((win t).map f) / t)
      atTop (𝓝 ((len d.cat).rk (d.F.map f)))

/-- Intermediate interface; users typically take `[GenericKit]` instead. -/
class GenericSeed where
  data (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C] :
    GenericSeedData C

section

variable [GenericSeed.{u}]
variable (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

/-- Category of generic fibers. -/
@[instance_reducible] def FG : Ac := (GenericSeed.data C).d.cat

/-- Generic localization. -/
@[instance_reducible] def gen : AF (FB C) (FG C) := (GenericSeed.data C).d.F

instance : Abel (FG C) := (GenericSeed.data C).abel
instance : Measured (FG C) := (GenericSeed.data C).measured

variable {C}

/-- Formal bundle underlying a generic object.
Definitional inverse to the object function of `gen C`. -/
@[instance_reducible] def FG.rep (X : FG C) : FB C := X

theorem gen_faithful {A B : FB C} : Function.Injective ((gen C).map (X := A) (Y := B)) :=
  (GenericSeed.data C).faithful

theorem StrictShort.gen {A B Z : FB C} {f : Mor A B} {g : Mor B Z}
    (h : StrictShort f g) :
    ShortExactA ((gen C).map f) ((gen C).map g) :=
  (GenericSeed.data C).strict_short h

theorem Mor.StrictMono.gen {A B : FB C} {f : Mor A B} (h : f.StrictMono) :
    ((gen C).map f).Monic :=
  (GenericSeed.data C).strict_mono h

theorem Mor.StrictEpi.gen {A B : FB C} {f : Mor A B} (h : f.StrictEpi) :
    ((gen C).map f).Epic :=
  (GenericSeed.data C).strict_epi h

theorem gen_lift_cut {B : FB C} (S : Sb (gen C B)) :
    ∃ (A Z : FB C) (f : Mor A B) (g : Mor B Z),
      StrictShort f g ∧ ((gen C).map f).range = S :=
  (GenericSeed.data C).lift_cut S

theorem len_gen (B : FB C) : len (FG C) (gen C B) = len C (win 1 B) :=
  (GenericSeed.data C).len_obj B

theorem tendsto_gen_rank {A B : FB C} (f : Mor A B) :
    Tendsto (fun d => (len C).rk ((win d).map f) / d)
      atTop (𝓝 ((len (FG C)).rk ((gen C).map f))) :=
  (GenericSeed.data C).tends f

end

structure GenericEvalData [GenericSeed.{u}] (C : Ac.{u}) [Abel C] [TauDepth C]
    [Measured C] [LengthComplete C] [LocalCore C] where
  ev : Eval C → Length (FG C) ℝ
  len_obj (e : Eval C) (B : FB C) : ev e (gen C B) = evlen e (win 1 B)
  tends {A B : FB C} (f : Mor A B) : ∀ᵐ e ∂evalLaw C,
    Tendsto (fun d => (evlen e).rk ((win d).map f) / d)
      atTop (𝓝 ((ev e).rk ((gen C).map f)))

/-- The local generic fiber construction. -/
class GenericKit extends GenericSeed.{u} where
  complete (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C] :
    LengthComplete (FG C)
  evals (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [LocalCore C] :
    GenericEvalData C

variable [GenericKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

instance : LengthComplete (FG C) := GenericKit.complete C

variable [LocalCore C]

/-- Evaluated rank. -/
def genLen : Eval C → Length (FG C) ℝ := (GenericKit.evals C).ev

theorem genLen_gen (e : Eval C) (B : FB C) :
    genLen e (gen C B) = evlen e (win 1 B) :=
  (GenericKit.evals C).len_obj e B

theorem ae_tendsto_genLen_rank {A B : FB C} (f : Mor A B) : ∀ᵐ e ∂evalLaw C,
    Tendsto (fun d => (evlen e).rk ((win d).map f) / d)
      atTop (𝓝 ((genLen e).rk ((gen C).map f))) :=
  (GenericKit.evals C).tends f

theorem continuous_genLen (X : FG C) : Continuous (fun e => genLen e X) := by
  change Continuous (fun e => genLen e (gen C (FG.rep X)))
  simp only [genLen_gen]
  exact continuous_evlen _

theorem integral_genLen (X : FG C) : (∫ e, genLen e X ∂evalLaw C) = len (FG C) X := by
  have h (B : FB C) : (∫ e, genLen e (gen C B) ∂evalLaw C) = len (FG C) (gen C B) := by
    simp only [genLen_gen, len_gen, integral_evlen]
  exact h (FG.rep X)

end OAI.NumberTheory.Langlands
