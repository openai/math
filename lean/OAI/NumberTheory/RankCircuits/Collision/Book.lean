/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Hears
public import OAI.NumberTheory.RankCircuits.Flags.Chart
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Parcel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Pas
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}
variable {S : NSA.Obj.{0}}

/-- Self-packing flag: Quiet under seats. -/
structure File (g : Scale) (b : Board S V) (X : V.Flag) : Prop where
  fits : X.Fits g
  hears ⦃P⦄ : zHt P = 0 → Hears g X (b.seat P) X

/-- Lane-valued flag family with leakage control through g (raw units). -/
structure Book (g : Scale) (b : Board S V) (X : (S ⟶ᵢ S) → V.Flag) : Prop where
  reg : Legal X
  fits (d) : (X d).Fits g
  hears ⦃d e P⦄ : zHt P = 0 → Fits P d e → Hears g (X d) (b.seat P) (X e)

variable {b : Board S V}

lemma File.book {X : V.Flag} (h : File g b X) : Book g b (fun _ => X) :=
  ⟨by legal, fun _ => h.fits, fun _ _ _ hp _ => h.hears hp⟩

lemma File.scale {X : V.Flag} (h : File g b X) {a ma} (ha : g.Mod a) :
    File g b (X.scale a ma) :=
  ⟨h.fits.scale ha, fun _ hp => (h.hears hp).scale ha⟩

namespace Book

variable {X Y : (S ⟶ᵢ S) → V.Flag} (h : Book g b X)
include h

lemma get (i) : File g b (X (iconst S i)) :=
  ⟨h.fits _, fun _ hp => h.hears hp (Fits.const _ _)⟩


lemma reindex (u : S ⟶ᵢ S) : Book g b (fun d => X (icomp u d)) :=
  have lx : Legal X := h.reg
  ⟨by legal, fun _ => h.fits _, fun _ _ _ hp hf => h.hears hp (hf.map _)⟩

lemma shift {a ma} (ha : g.Mod a) : Book g b (fun d => (X d).shift a ma) :=
  have lx : Legal X := h.reg
  ⟨by legal, fun d => (h.fits d).shift ha, fun _ _ _ hp hf => (h.hears hp hf).shift a ma⟩

lemma scale {a ma} (ha : g.Mod a) : Book g b (fun d => (X d).scale a ma) :=
  have lx : Legal X := h.reg
  ⟨by legal, fun d => (h.fits d).scale ha, fun _ _ _ hp hf => (h.hears hp hf).scale ha⟩

lemma add (k : Book g b Y) : Book g b (fun d => X d + Y d) :=
  have lx : Legal X := h.reg
  have : Legal Y := k.reg
  ⟨by legal, fun d => (h.fits d).add (k.fits d),
    fun _ _ _ hp hf => (h.hears hp hf).add (k.hears hp hf)⟩

lemma seg (k : Book g b Y) (t) : Book g b (fun d => (X d).seg (Y d) t) :=
  have lx : Legal X := h.reg
  have : Legal Y := k.reg
  ⟨by legal, fun d => (h.fits d).seg (k.fits d) t,
    fun _ _ _ hp hf => (h.hears hp hf).seg (k.hears hp hf) t⟩

lemma inf (k : Book g b Y) : Book g b (fun d => X d ⊓ Y d) :=
  have lx : Legal X := h.reg
  have : Legal Y := k.reg
  ⟨by legal, fun d => (h.fits d).inf (k.fits d),
    fun _ _ _ hp hf => (h.hears hp hf).inf (k.hears hp hf)⟩

lemma sup (k : Book g b Y) : Book g b (fun d => X d ⊔ Y d) :=
  have lx : Legal X := h.reg
  have : Legal Y := k.reg
  ⟨by legal, fun d => (h.fits d).sup (k.fits d),
    fun _ _ _ hp hf => (h.hears hp hf).sup (k.hears hp hf)⟩



lemma smul {u : (S ⟶ᵢ S) → V.Aut} (lu : Legal u)
    (hu : ∀ ⦃d e P⦄, zHt P = 0 → Fits P d e →
      SemiconjBy (b.seat P) (u d).hom (u e).hom) :
    Book g b (fun d => u d • X d) :=
  have : Legal X := h.reg
  ⟨by legal, fun d => (h.fits d).map (u d).cutMap,
    fun _ _ _ hp hf => (h.hears hp hf).smul (hu hp hf)⟩

end Book
end OAI.NumberTheory.RankCircuits.Collision
