module

public import OAI.NumberTheory.Langlands.Low.Dock
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.UFrame.BrewWindow

/-!
# Passive windows of a brew

Assuming the passive window interface componentwise, we get a stepped
passive system. The input depth units may vary (e.g. when brewing after a
scale change); stepped depths match exactly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac
open Filter

variable [Wires.ExtensionKit.{0,0}]

/-- Passive system. -/
structure System (B : Cloud) [B.Central] (u : Units) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [tauDepth : TauDepth C]
  [localCore : LocalCore C]
  [semTensor : SemTensor C]
  [tailTensor : TailTensor C]
  [starTensor : StarTensor C]
  [windowTensor : WindowTensor C]
  [scalar : Subsingleton (Eval C)]
  F : TFun B.N (FB C)
  light : Flame B F u

attribute [instance] System.abel System.measured System.tauDepth
  System.localCore System.semTensor System.tailTensor System.starTensor
  System.windowTensor System.scalar

variable [Serre.Available.{0}] [Brew]
variable {I : Type} (U : UFrame I) {B : I → Cloud} [∀ i, (B i).Central]
variable {u : I → Units}

/-- Before limiting. -/
abbrev RawCut (A : ∀ i, System (B i) (u i)) (d : ℝ) (X : (U.brew B).N) :=
  ∀ i, Sb (win ((u i).depth d) ((A i).F (U.pass B i X)))

/-- Unrestricted tail rectangle at passive wires. -/
def box {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    (F : TFun N (FB C)) {d} {X Y : N} (s : Sb (win d (F X))) (t : Sb (win d (F Y))) :
    Sb (win d (F (X ⊗ₒ Y))) :=
  ((win d).map (F.mul X Y).hom).push (s.tensor t)

/-- Opposite tail rectangle via comparison. -/
def dualBox {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [StarTensor C] [WindowTensor C]
    (F : TFun N (FB C)) {d} {X Y : N} (s : Sb (win d (F X))) (t : Sb (win d (F Y))) :
    Sb (win d (F (X ⊗ₒ Y))) :=
  ((win d).map (F.mul X Y).inv ≫ₐ winComp d _ _ ≫ₐ s.proj ⋆ₐ t.proj).ker

/-- Limit passive system over the brew. -/
structure Church (A : ∀ i, System (B i) (u i))
    extends System (U.brew B) .standard where
  stitch {d : ℝ} {X : (U.brew B).N} :
    RawCut U A d X → Sb (win d (F X))
  onto {d X} (s : Sb (win d (F X))) : ∃ f, stitch f = s
  cut_stitch {d X} (hd : 0 < d) (f : RawCut U A d X) :
    light.cut hd (stitch f) = U.bsub B d X (fun i => (A i).light.cut hd (f i))
  tail (d : ℝ) (X Y : (U.brew B).N) :
    (∀ᶠ i in U.f, Nonempty (IsoA (U.pass B i X) (U.pass B i Y))) →
    Nonempty (IsoA (win d (F X)) (win d (F Y)))
  complete [U.CI] : LengthComplete C
  stitch_len {d X} (s : RawCut U A d X) :
    Tendsto (fun i => (len _).sb (s i) / (u i).depth 1) U.f (nhds ((len _).sb (stitch s)))
  stitch_top (d X) : stitch (d := d) (X := X) (fun _ => ⊤) = ⊤
  stitch_bot (d X) : stitch (d := d) (X := X) (fun _ => ⊥) = ⊥
  stitch_sup {d X} (s t : RawCut U A d X) :
    stitch (fun i => s i ⊔ t i) = stitch s ⊔ stitch t
  stitch_inf {d X} (s t : RawCut U A d X) :
    stitch (fun i => s i ⊓ t i) = stitch s ⊓ stitch t
  stitch_box {d X Y} (s : RawCut U A d X) (t : RawCut U A d Y) :
    stitch (fun i => box (A i).F (s i) (t i)) = box F (stitch s) (stitch t)
  stitch_dualBox {d X Y} (s : RawCut U A d X) (t : RawCut U A d Y) :
    stitch (fun i => dualBox (A i).F (s i) (t i)) = dualBox F (stitch s) (stitch t)
  stitch_push {d} {X Y : (U.brew B).N} (f : Mor X Y) (s : RawCut U A d X) :
    stitch (fun i => ((win _).map ((A i).F.map ((U.pass B i).map f))).push (s i)) =
      ((win d).map (F.map f)).push (stitch s)
  stitch_up_push {c d X} (h : c ≤ d) (s : RawCut U A c X) :
    stitch (fun i => (up _ ((u i).mono h)).push (s i)) = (up _ h).push (stitch s)
  stitch_down_push {c d X} (h : c ≤ d) (s : RawCut U A d X) :
    stitch (fun i => (down _ ((u i).mono h)).push (s i)) = (down _ h).push (stitch s)
  stitch_pull {d} {X Y : (U.brew B).N} (f : Mor X Y) (s : RawCut U A d Y) :
    stitch (fun i => ((win _).map ((A i).F.map ((U.pass B i).map f))).pull (s i)) =
      ((win d).map (F.map f)).pull (stitch s)
  stitch_up_pull {c d X} (h : c ≤ d) (s : RawCut U A d X) :
    stitch (fun i => (up _ ((u i).mono h)).pull (s i)) = (up _ h).pull (stitch s)
  stitch_down_pull {c d X} (h : c ≤ d) (s : RawCut U A c X) :
    stitch (fun i => (down _ ((u i).mono h)).pull (s i)) = (down _ h).pull (stitch s)

/-- Brewing yields a Church. -/
class ChurchAPI : Prop where
  exists_church {I : Type} (U : UFrame I) {B : I → Cloud} [∀ i, (B i).Central]
    {u : I → Units} (A : ∀ i, System (B i) (u i)) :
    Nonempty (Church U A)

/-- Brew passive systems. -/
def church [ChurchAPI] (A : ∀ i, System (B i) (u i)) : Church U A :=
  Classical.choice (ChurchAPI.exists_church U A)

end OAI.NumberTheory.Langlands.Low
