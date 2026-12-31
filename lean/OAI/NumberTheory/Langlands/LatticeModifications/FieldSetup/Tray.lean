module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Pan.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Calendar

/-!
# Tray: a pan in a palette

Each pan uses one or two docks. Its input trajectory on either
lane is for a specified variant (and the color of that dock). For
output data it uses the plate at its left dock.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Engine

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ss : Finset Bool} {ι : Type}
    {p : Nat.Primes} {l : S.Scope p}

def Garland.library {G : Garland a ss ι} (X : G.Plates l) :
    Library ι S.chassis p :=
  fun d => (X d.tag).traj (S.dial (G.color d.tag) d.variant) d.summand

structure Tray (G : Garland a ss ι) (M : Marks a) where
  pan : M.Pan
  tag : pan.Rows → ι
  variant : pan.Rows → S.clock.Variant
  side : (G.side (tag (left _))).val = pan.side

namespace Tray

variable {G : Garland a ss ι} {M : Marks a} (r : Tray G M)

def dock (i : r.pan.Rows) : Dock S.clock ι := ⟨r.pan.k, r.tag i, r.variant i⟩

def inputs (X : G.Plates l) : r.pan.Inputs p :=
  fun i => Garland.library X (r.dock i)

def output (X : G.Plates l) : l.Plate a r.pan.side :=
  r.side ▸ X (r.tag (left _))

def dial (i : r.pan.Rows) := S.dial (G.color (r.tag i)) (r.variant i)

def Aligned (X : G.Plates l) (g : Offset S.n F) : Prop :=
  ∀ h,

    let L := X (r.tag (left _))
    let R := X (r.tag (right h))
    R.h = L.h * Offset.adel g ∧ R.degree = L.degree

lemma mild_output {X : G.Plates l} {F₀ : S.Metar} {s u}
    (h : Garland.Mild X F₀ s u) : (r.output X).Weather F₀ s u :=
  Eq.rec (motive := fun t e => (e ▸ X (r.tag (left _)) : l.Plate a t).Weather ..)
    (h _) r.side

end Tray
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
