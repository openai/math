module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry

/-!
# Pit on a general setup

Same template as `bandstand`, with the given splitter and
at the lock of `ban`. We will certify the box consisting just of
the mic of each entry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk

open CategoryTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (T : Tower W.B) [LevelPolicy T.K] [HasPicard T.K]

def rep (a : T.Z) (x : Idele S.E) : Prop :=
  ∃ z, ZF.subtype T.K S.split.base z = a ∧
    IdeleClass.mk S.E x = (picard T.K S.split.base z)⁻¹

abbrev pit : Pit S (level W T) W.R where
  staff := W.f.rep
  ban := ban S
  rep := rep W T
  airy D _ _ w M x := ∃ _ : W.f.lift.Sound,
    (W.f.lift.spray 1).Foam D (A := W.R w M) x

variable {W T} [T.ProductLaws]

section
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
variable {V : TFun W.B.R.N (FB C)}

abbrev Entry.mic (d : Entry W T) (v : Vocal (W.f.rep.seq V.core) d.o.geo)
    (g : Take d.donor V) : (pit W T).Mic where
  p := d.donor.p
  scope := d.l
  C := C
  g := V
  tuner := W.f.tuner
  geo := d.o.geo
  choir := d.o.choir
  vocal := v
  r := g.r (level W T) d.small
end

namespace Watch
variable (a : Watch W T)

abbrev mic (d : Entry W T) := d.mic d.o.vocal (a.sheet d.donor)

lemma plays (d : Entry W T) :
    (a.mic d).r.Plays (a.sheet d.donor).still (a.sheet d.donor).cantata :=
  (a.sheet d.donor).plays _ _

def box : Set (pit W T).Mic := Set.range a.mic

lemma has (d : Entry W T) : a.mic d ∈ a.box := ⟨_, rfl⟩

end Watch
end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
