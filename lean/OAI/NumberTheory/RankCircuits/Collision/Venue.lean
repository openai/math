/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Book
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Route

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Pas
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}
variable {S : NSA.Obj.{0}} [HIdx S]

/-- Unit scale venue. -/
structure Room (g : Scale) (V : C.Obj) : Prop where
  small : g < G
  lower : (1 : ℝˢ) ≼ₐ[g.v] V.dim
  upper : g.Mod V.dim

lemma Room.unit_eq (h : Room g V) : V.volumeUnit = V.dim :=
  V.volumeUnit_eq (by rtrop only [h.lower, h.small, V.dim_nonneg])

lemma Room.mass (h : Room g V) : V.unitView.mass = 1 :=
  V.mass_volView _ h.unit_eq

/-- Room plus seat accounting. -/
structure Venue (g : Scale) (b : Board S V) : Prop extends Room g V where
  seats : Stacks (G.res g.v) b

lemma unit_bound (hg : g ≤ G) {X : V.Flag} (hx : X.Fits g) :
    ∃ r, r ≼ₐ[G.res g.v] 1 ∧ X.unitPt.box r := by
  obtain ⟨r,m,b⟩ := hx
  exact ⟨G.res r, by rtrop, b.unitPt (by trop)⟩


lemma unit_leak (h : Room g V) {X Y : V.Flag} {f : V.End} (p : Hears g X f Y) :
    X.unitPt.leak f Y.unitPt ≺ₐ[G.res g.v] 1 := by
  have e := ((V.unitView.projects_project X X.fits_same).leak_left f
    (V.unitView.projects_project Y Y.fits_same) rfl).2
  rw [read_unitView, h.unit_eq] at e
  rtrop only [p,h.lower,h.small,e]

variable {b : Board S V}

lemma File.wrapped {X : V.Flag} (h : File g b X) (v : Venue g b) :
    Wrapped (G.res g.v) b X.unitPt :=
  ⟨v.seats, unit_bound v.small.le h.fits, fun _ hm => unit_leak v.toRoom (h.hears hm)⟩

lemma Book.packed {X} (h : Book g b X) (v : Venue g b) :
    Packed (G.res g.v) b (fun r => (X r).unitPt) :=
  have : Legal X := h.reg
  ⟨v.seats, by legal, fun d => unit_bound v.small.le (h.fits d),
    fun _ _ _ hm hf => unit_leak v.toRoom (h.hears hm hf)⟩

lemma Book.parcel {X} (h : Book g b X) (v : Venue g b) :
    Parcel (G.res g.v) b (X (iid S)).unitPt (fun i => (X (iconst S i)).unitPt) :=
  ⟨_, h.packed v,rfl,rfl⟩

end OAI.NumberTheory.RankCircuits.Collision
