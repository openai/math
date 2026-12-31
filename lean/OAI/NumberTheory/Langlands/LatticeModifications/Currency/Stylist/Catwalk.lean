module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist.Design
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint.Dress
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Implant
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Mint.Combo
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.PackAPI

/-!
# Poses through individual gauges (P4 pairing)

Use `exists_room` to pick `s`.
No probes assumed yet.
Two grids:
* present the poses to the transplant solver;
* simultaneously use those stamps' genuine batches for the
  interpretation.
In particular the comparison used in the pose is the sum
of individual gauged readings on spectators. The imprint in
`style_paired` uses ordinary batching, so also the actual kernels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist

open CategoryTheory.Langlands

open Pair
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {v w : Venue.{0} d r} {s : Pocketlet T r}
variable {ι κ : Type} {n : ι → ℕ} {n' : κ → ℕ} {p : Panel n} {q : Panel n'}
variable {m : Mosaic v.hall p} {x : Design m}

lemma slot_read (p : Mint (.id S) v) (i : p.ix) (a : S) :
    ((p.lodge.down.atom i).run a).hom =
      A.wr (p.twist i).hom a ≫ₐ ((v.hall.atom (p.idx i)).run a).hom := by
  change F.map (aid _) ≫ₐ _ = _
  erw [F.map_aid, Mor.aid_seq]
  rfl

lemma single_read (hr : Room x s) (i : p.Point) (a : S) :
    (((mint hr).lodge.down.atom i).run a).hom =
      A.wr (x.twist i).hom a ≫ₐ ((v.hall.atom (m.tile i)).run a).hom :=
  slot_read (mint hr) i a

variable [Finite ι] (hr : Room x s) (b : Budget) (P : Price v.cat)

/-- Pose at this price through these individual representatives. -/
abbrev style : Pose (.id S) v.batch :=
  Pose.make (mint hr).pack ((stamp hr).booth b P)

lemma style_idx :
    (style hr b P).idx = (m.booth b P).idx := rfl

lemma style_screen :
    (style hr b P).screen = (m.booth b P).screen := rfl

lemma style_good [TensorExact S] (hv : v.hall.Good)
    (pass : (stamp hr).dress.Passes)
    (proj : (m.raster.screen b).Projects P) :
    (style hr b P).Good :=
  Pose.make_good _ _ ((stamp hr).good_of_dress b P hv pass proj)

lemma style_compare :
    (style hr b P).compare =
      ((stamp hr).dress.booth b P).station.compare :=
  funext fun _ => Mint.pack_compare (mint hr) _

omit [Finite ι] in
lemma bundle_fixed {I : Type} [Finite I] (f : I → p.Point) :
    (mint hr).sumTwist f =
      Splice.add F F (fun i => x.twist (f i)) := by
  apply IsoA.ext
  apply (F.biproIso ((mint hr).target ∘ f)).hom_isIso.cancel_right.mp
  refine bipro.ext_in fun i => ?_
  rw [Mor.seq_assoc, Mor.seq_assoc, F.biproIso_hom_proj]
  exact ((mint hr).proj f i).trans (Splice.proj F F (fun j => x.twist (f j)) i).symm

def retwist (x : Design m) (b : Budget) (P : Price v.cat)
    (δ : ∀ i : (p.format b).Label,
      IsoA (F (bipro (x.wire ∘ Panel.entry b i)))
        (F (v.batch.hall.wire ((m.booth b P).idx i)))) :
    Pose (.id S) v.batch where
  shape := p.format b
  slot i := ⟨(m.booth b P).idx i, bipro (x.wire ∘ Panel.entry b i), δ i⟩
  price := P
  edge u k := bipro.matrix (x.edge u k)
  move := (m.booth b P).move

lemma style_ret :
    style hr b P = retwist x b P (fun i => (mint hr).sumTwist (Panel.entry b i)) :=
  rfl

private lemma fixed :
    style hr b P =
      retwist x b P (fun i => Splice.add F F (fun j => x.twist (Panel.entry b i j))) :=
  (style_ret hr b P).trans
    (congrArg (retwist x b P) (funext fun i => bundle_fixed hr (Panel.entry b i)))

/-- Pose independent of the pocket choice, e.g., throughout a family
of appointments. -/
theorem style_same {s' : Pocketlet T r} (hs : Room x s') :
    style hr b P = style hs b P :=
  (fixed hr b P).trans (fixed hs b P).symm

variable [Finite κ] {m' : Mosaic w.hall q} {y : Design m'} (hs : Room y s)
    (b' : Budget) (P' : Price w.cat)
    {M : Type} {c : Deal v.hall w.hall M} {k : Cuts x y M}

/-- The poses are paired; their imprint uses the given kernels via
ordinary batching. -/
theorem style_paired (h : Aligns x y c k) (he : F.Exact) :
    (style hr b P).Paired (style hs b' P')
      (imprint ((stamp hr).dress.booth b P)
        ((stamp hs).dress.booth b' P') (deal hr hs c k).batch)
      c.batch :=
  Pose.make_paired _ _ _ _ ((swivels hr hs h).pack c he)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Stylist
