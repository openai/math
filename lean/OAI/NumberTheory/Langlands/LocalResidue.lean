module

public import OAI.NumberTheory.Langlands.FB.FBTensor
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Residue rank interface

The shrinking-depth limit of formal bundles (scalar case). Interface
needs just rank and exactness data; the construction will use zoom.
No completeness assumption on the input.

Assume `[ResidueKit]`; construction of this class will use GenericKit etc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac Topology
open Filter

universe u

structure ResidueData (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] where
  cat : Ac.{u}
  [abel : Abel cat]
  [measured : Measured cat]
  [complete : LengthComplete cat]
  [tensor : Tensor cat]
  [exact : TensorExact cat]
  [multiplicative : TensorMeasured cat]
  f : TFun (FB C) cat
  mono {A B : FB C} {i : Mor A B} : i.StrictMono → (f.map i).Monic
  epi {A B : FB C} {p : Mor A B} : p.StrictEpi → (f.map p).Epic
  short {A B E : FB C} {i : Mor A B} {p : Mor B E} : StrictShort i p →
    ShortExactA (f.map i) (f.map p)
  length (A : FB C) : len cat (f A) = len C (win 1 A)
  tends {A B : FB C} (g : Mor A B) :
    Tendsto (fun d ↦ (len C).rk ((win d).map g) / d)
      (𝓝[>] 0) (𝓝 ((len cat).rk (f.map g)))

class ResidueKit where
  data (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] : ResidueData C

variable [ResidueKit.{u}]
variable (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

def Residue : Ac := (ResidueKit.data C).cat

instance : Abel (Residue C) := (ResidueKit.data C).abel
instance : Measured (Residue C) := (ResidueKit.data C).measured
instance : LengthComplete (Residue C) := (ResidueKit.data C).complete
instance : Tensor (Residue C) := (ResidueKit.data C).tensor
instance : TensorExact (Residue C) := (ResidueKit.data C).exact
instance : TensorMeasured (Residue C) := (ResidueKit.data C).multiplicative

def res : TFun (FB C) (Residue C) := (ResidueKit.data C).f

variable {C} {A B E : FB C}

theorem Mor.StrictMono.res {i : Mor A B} (hi : i.StrictMono) :
    ((res C).map i).Monic :=
  (ResidueKit.data C).mono hi

theorem Mor.StrictEpi.res {p : Mor A B} (hp : p.StrictEpi) :
    ((res C).map p).Epic :=
  (ResidueKit.data C).epi hp

theorem StrictShort.res {i : Mor A B} {p : Mor B E} (s : StrictShort i p) :
    ShortExactA ((res C).map i) ((res C).map p) :=
  (ResidueKit.data C).short s

theorem len_res (A : FB C) : len (Residue C) (res C A) = len C (win 1 A) :=
  (ResidueKit.data C).length A

theorem rk_res (g : Mor A B) :
    Tendsto (fun d ↦ (len C).rk ((win d).map g) / d)
      (𝓝[>] 0) (𝓝 ((len (Residue C)).rk ((res C).map g))) :=
  (ResidueKit.data C).tends g

end OAI.NumberTheory.Langlands
