module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LensLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split

/-!
# Lens masks

We use lens screens that split exactly into panes on masking either or
both endpoints. (To be obtained by taking the generated closed lattice,
rather than the full ambient subobject lattice.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky} {S : Static}

namespace Shot

/-- Partition of a lens by masking the endpoints. Includes as special
cases any partition on the first or second slot or a Cartesian product. -/
structure Panes {ι : Type*} [Fintype ι] (d : Shot) (X Y : Shape K) (U V : ι → Shape K)
    : Prop where
  left (i) : (U i).Mask X
  right (i) : (V i).Mask Y
  apart : Pairwise fun i j => (U i).Apart (U j) ∨ (V i).Apart (V j)
  sum : d.area X Y = ∑ i, d.area (U i) (V i)

end Shot

namespace Surface

variable {d : Shot} {X Y X' Y' : Shape K}

section
variable (F : Surface K S)

/-- Characterization of the beam on lenses induced by masks on the slots. -/
structure IsFocus (d : Shot) (m : X'.Mask X) (n : Y'.Mask Y)
    (b : Beam (F.lens d X Y).screen (F.lens d X' Y').screen) : Prop where
  exact : b.Exact
  left : b.comp (F.left d X Y) = (F.left d X' Y').comp (F.res m)
  right : b.comp (F.right d X Y) = (F.right d X' Y').comp (F.res n)
structure HasFocus : Prop where
  unique {d : Shot} {X Y X' Y' : Shape K} (h : d.On X Y)
      (m : X'.Mask X) (n : Y'.Mask Y) :
    ∃! b, F.IsFocus d m n b

end

namespace HasFocus

variable {F : Surface K S} (hf : F.HasFocus)
  (h : d.On X Y) (m : X'.Mask X) (n : Y'.Mask Y)

/-- Focus on the smaller lens specified by masking either endpoint. -/
def focus : Beam (F.lens d X Y).screen (F.lens d X' Y').screen :=
  (hf.unique h m n).exists.choose

theorem isFocus : F.IsFocus d m n (hf.focus h m n) :=
  (hf.unique h m n).exists.choose_spec

theorem eq_focus {b} (hb : F.IsFocus d m n b) : b = hf.focus h m n :=
  (hf.unique h m n).unique hb (hf.isFocus h m n)

end HasFocus

structure FocusLaw (F : Surface K S) : Prop extends F.HasFocus where
  focus_split {ι : Type} [Fintype ι] {d : Shot} {X Y : Shape K}
      (h : d.On X Y) {U V : ι → Shape K} (p : d.Panes X Y U V) :
    Split (F.lens d X Y).screen (fun i => (F.lens d (U i) (V i)).screen)
      (fun i => toHasFocus.focus h (p.left i) (p.right i))
      (fun i => d.area (U i) (V i) / d.area X Y)

end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
