module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.RosebudData
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flick
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

/-!
# Footprint of earlier widths at a pair of larger palettes

The width-indexed eyes are the atoms used by pairing halls.
We say the larger pair has the earlier footprint when each eye
has an eye there of the same width, the arrows on record categories
carry observations at matching eyes (via active wire changes),
and the two-slot kernels are intertwined at these pairs of eyes.

The footprint will cover earlier chosen systems even when changing their
records requires comparing via a joint supply.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open scoped Ac

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}

variable {e : Spool f U} {c : Seal.Mode}
  {F G F' G' : Face} {m n : f.records I}
  {u v u' v' : Qty → Prop} {Z : Type}

variable (x : Bare e F m c u) (y : Bare e G m c v)
  (X : Bare e F' n c u') (Y : Bare e G' n c v')

def Present : Prop :=
  ∀ i : x.Eye, ∃ k : X.Eye, i.w = k.w

abbrev EyeChange (i : x.Eye) (k : X.Eye) :=
  IsoA (f.see U (x.hall.wire i)) (f.see U (X.hall.wire k))

structure EyeLift (g : x.O.venue.C ⟶ X.O.venue.C) where
  present : Present x X
  flick : Flick x.O X.O g
  keeps (i k) : EyeChange x X i k → Prop
  lift (i : x.Eye) (k : X.Eye) : i.w = k.w → ∃ δ, keeps i k δ
  width {i k δ} : keeps i k δ → i.w = k.w
  glow {i k δ} : keeps i k δ → flick.Glow x.lens X.lens i k δ
  enhancement : Enhanced x X g keeps

def Footprint (gx : x.O.venue.C ⟶ X.O.venue.C) (gy : y.O.venue.C ⟶ Y.O.venue.C)
    (d : Deal x.hall y.hall Z) (D : Deal X.hall Y.hall Z) : Prop :=
  ∃ (p : EyeLift x X gx) (q : EyeLift y Y gy),
    ∀ {i k δ j l ε}, p.keeps i k δ → q.keeps j l ε →
      d.mass i j = D.mass k l ∧ ∀ ω, Swivel e.d δ ε
        ((f.see U).sub (d.ker i j ω)) ((f.see U).sub (D.ker k l ω))

end OAI.NumberTheory.Langlands.LatticeModifications.Single
