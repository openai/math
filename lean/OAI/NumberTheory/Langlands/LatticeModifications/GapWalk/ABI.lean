module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pyre
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Invitation

/-!
# Record gap through a horizontal walk

The gap of a backed yaw cut at ordinary seed transports in the expected
way through *any* change of supply pad. This is used to give trace readings
at narrow palettes with **narrow pads**: when going to a covering
palette, before widening one may freely move to a pad serving it.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.GapWalk

open _root_.CategoryTheory DG Lab Probe
open Supply PIT Emission XP Oriel
open scoped Ac

set_option autoImplicit false

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {U : UFrame I} {x : Years K T}

abbrev paint (t : Narrow x) (g : Face) (a y : ℚ) (m : T.Records) :=
  (t.duo g a m).hi y

abbrev seat (x : Years K T) (U : UFrame I) (g : Face) (m : T.Records) :=
  (x.scene U g m).seed.Obj

abbrev width {g m} (w : seat x U g m) := w.1.val.width

/-- Reading preservation across the given arrow for all ordinary seeds
of common width. -/
def Preserves (t : Narrow x) (p : x.Buttons) (s : ℕ → ℕ)
    (g : Face) (a : ℚ) (c : Seal.Mode) {m n : T.Records}
    (h : (x.venue U c g m).C ⟶ (x.venue U c g n).C) : Prop :=
  ∀ {w : seat x U g m} {v : seat x U g n}, Ordinary w → Ordinary v → width w = width v →
    ∀ {y}, 0 ≤ y → ∀ {χ}, IsCharge (C := (x.venue U c g n).C.triCat) χ →
      gap x U p s c g m w (paint t g a y m) (χ ∘ h.h.obj) =
      gap x U p s c g n v (paint t g a y n) χ

structure Rule (t : Narrow x) (β : TempoBand U) (p : x.Buttons) (s : ℕ → ℕ)
    (B : T.Patch) (g F : Face) (a : ℚ) (c : Seal.Mode) : Prop where
  walk {i j} : B.Fits β g F i → B.Fits β g F j → i.tempo ≤ j.tempo →
    Preserves t p s g a c ((bareDepot K c).walk x B g F i j)
  incl {d e m n} :
    Stand β p s B g F d m → Stand β p s B g F e n →
    d ⊆ e → Theme.Agree d m n → x.Incl U p s g m n 1 →
    Preserves t p s g a c ((bareDepot K c).incl U x g m n)

class Law : Prop where
  rule [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {U : UFrame I} {x : Years K T} {t : Narrow x} {β : TempoBand U} {p s B g F a} {c : Seal.Mode} :
    x.Ground β p s B g F → Oath β p s B g F a t → c.up →
    Rule t β p s B g F a c

end OAI.NumberTheory.Langlands.LatticeModifications.GapWalk
