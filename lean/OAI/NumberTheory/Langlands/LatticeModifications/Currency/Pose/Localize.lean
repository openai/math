module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose.Implant
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Drop

/-!
# Expose one or several poses via suitable mints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}


namespace Pose

open CategoryTheory.Langlands

variable {t : Tax R S} {v : Venue.{u} d r} {w : Venue.{u'} d r}
    (x : Pose t v) (y : Pose t w)

/-- Support condition for minting after shrinking. -/
def Ready (s : Pocketlet T r) : Prop :=
  ∀ i, d.Supports s.zoneᶜ (x.twist i).hom

lemma ready_away [Finite x.shape.Label] :
    ∃ z : T.Region, T.Tiny z ∧ ∀ s : Pocketlet T r, Disjoint s.zone z → x.Ready s := by
  classical
  let := Fintype.ofFinite x.shape.Label
  choose f hf hu using fun i => d.exists_tiny (x.twist i).hom
  refine ⟨Finset.univ.sup f, ?_, fun s h i => (hu i).mono ?_⟩
  · exact Finset.sup_induction T.tiny_bot (fun _ h _ => h.sup) (fun i _ => hf i)
  · exact (Finset.le_sup (f := f) (Finset.mem_univ i)).trans (le_compl_iff_disjoint_right.mpr h.symm)

lemma together [Finite x.shape.Label] [Finite y.shape.Label] (b : T.Bank r) :
    ∃ s, x.Ready s ∧ y.Ready s := by
  obtain ⟨z,hz,f⟩ := x.ready_away
  obtain ⟨z',hz',g⟩ := y.ready_away
  obtain ⟨s,h⟩ := Pocketlet.exists_avoiding b (hz.sup hz')
  exact ⟨s, f s (h.mono_right le_sup_left), g s (h.mono_right le_sup_right)⟩

variable {x y} {s : Pocketlet T r}
namespace Ready
variable (rx : x.Ready s) (ry : y.Ready s)

/-- Issue with exactly the pose labels. -/
abbrev mint (rx : x.Ready s) : Mint t (s.shrink v) where
  ix := x.shape.Label
  idx := x.idx
  wire := x.wire
  twist := x.twist
  support := rx

abbrev booth : Booth rx.mint.lodge.down where
  shape := x.shape
  idx := id
  price := x.price
  edge := x.edge
  move := x.move

lemma make_eq : make rx.mint rx.booth = x := rfl

variable {M : Type}

abbrev deal (k : Imprint x.wire y.wire M) : Deal rx.mint.lodge.down ry.mint.lodge.down M :=
  ⟨k.ker, k.mass⟩

lemma swivels {k : Imprint x.wire y.wire M} {c : Deal v.hall w.hall M}
    (p : x.Paired y k c) :
    rx.mint.Swivels ry.mint (rx.deal ry k) (s.deal c) :=
  ⟨p.test, fun i j => congrFun (p.mass i j)⟩
end Ready

variable [TensorExact R] [TensorExact S]

lemma Ready.good (rx : x.Ready s) (hx : x.Good) (hv : v.hall.Good) :
    rx.booth.Good :=
  booth_good rx.mint rx.booth (Lodge.good _ (rx.mint.up_good (s.hall_good hv))) hx

theorem Good.station_good (hx : x.Good) (hv : v.hall.Good) (b : T.Bank r) :
    x.station.Good := by
  have := hx.projects.ok.finite
  obtain ⟨_,rx,-⟩ := together x x b
  exact station_good_of_make rx.mint rx.booth (rx.good hx hv)

end Pose
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
