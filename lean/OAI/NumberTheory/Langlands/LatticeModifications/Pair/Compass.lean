module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Adaptor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flywheel

/-! # Reading the throttle wire

For the throttle in Iceland, we identify its wire directly via θ,
including with the **same** rises as in Reload. θ here uses the
coordinates for Throttle, i.e., engine realization via the coefficient
action.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Pocket ActionA Recast
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

section
variable {H : Ac.{0}} [Tensor H] {s : Format} (e : Engine H s) {X : H}

/-- Read by θ tensored with Y. -/
def readBy (θ : Mor (e.real X) (e.box e.seed)) (Y) :
    Mor (e.real (X ⊗ₒ Y)) (e.box (e.w Y)) :=
  (e.coeffAction.assoc e.one X Y).inv ≫ₐ
  e.coeffAction.map θ (aid Y) ≫ₐ
  (e.boxData.move e.seed Y).hom

private lemma span (θ : e.Theta X) (u : Mor (e.real X) (e.box e.seed))
    (eq : θ.left ≫ₐ u = θ.right) (Y : H) :
    θ.inWire Y ≫ₐ readBy e u Y = θ.inBox Y := by
  unfold Engine.Theta.inWire readBy Engine.Theta.inBox
  rw [Mor.seq_assoc, IsoA.hom_inv_seq, ← Mor.seq_assoc, ← e.coeffAction.map_seq,
    eq, Mor.aid_seq]

end

namespace Album.SetUp
variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C] {J : Type*} {v : Album F C.triCat J} {y : ActionA E (world U H)}
    {K : BUP U (fun _ => C)}
    {ι : Type} [Finite ι] {w : ι → ℕ} {g : Panel w}
    {q : (regular (world U H)).ModData y F}
    {s : v.SetUp q d r} {a : v.Band g} {b : Budget}
    (P : Price C.triCat) (p : Flash.Script (s.box a b))

/-- θ in engine coordinates: first unspin, then use p. -/
def thetaMap (i : I) :
    Mor ((s.motor a b P).engine.real ((s.box a b).wire.rep i)) ((s.box a b).view v.seed) :=
  (spun q _).inv ≫ₐ (direction P p i).right

private lemma compass (link : Linked A q) (i : I) (Y : H) :
    (spun q _).inv ≫ₐ A.wr (p i) (diagonal U Y) ≫ₐ
      (Flash.lamp (a := s.box a b) _).hom =
    readBy (s.motor a b P).engine (thetaMap P p i) Y := by
  have hu : (direction P p i).left ≫ₐ thetaMap P p i = (direction P p i).right := by
    exact IsoA.hom_inv_seq ..
  have t := span (s.motor a b P).engine _ _ hu Y
  erw [inWire, inBox _ _ link, Mor.seq_assoc] at t
  have t' := (IsoA.hom_isIso _).cancel_left.mp t
  erw [← t', IsoA.inv_hom_seq]
  rfl

theorem identify_row [VaporAPI H U]
    {m : Reel s.player K} {z : Recast F}
    (t : Flash m z (s.box a b)) (link : Linked A q)
    (wire : (fly P t).Wired)
    (v₀ : world U H) (rise : m.Riser v₀)
    (shows : (t.scene rise).hom = (z.push ((s.box a b).wire ⊗ₒ v₀)).hom ≫ₐ t.edited p v₀) :
    (wire.throttle.identify v₀ (m.useRow v₀).pre rise).hom =
      (plan U E).map _ _ (fun i ↦ readBy (s.motor a b P).engine (thetaMap P p i) (v₀.rep i)) := by
  erw [wire.identify_eq]
  let Y := (s.box a b).wire ⊗ₒ v₀
  change ((z.spoolup q Y).inv ≫ₐ (z.push Y).inv) ≫ₐ (t.scene rise).hom = _
  rw [shows, Mor.seq_assoc, IsoA.inv_hom_seq]
  change (plan U E).map _ _ _ ≫ₐ (plan U E).map _ _ _ = _
  erw [← ULPlan.map_seq]
  exact (plan U E).map_congr _ _ (fun i ↦ compass P p link i (v₀.rep i))

end Album.SetUp
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
