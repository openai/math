module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Projection
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Liftable

/-!
# Bounds for full registers

We control the order relative to the marker and require that the action lift
to the microscopic scale. We formulate the closure properties needed to
preserve these bounds under repeated projection.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState Register FullRegister
open scoped Alphabet

variable [StateSpace.Facts] [Microstates.Ready]
variable {ι α : Type} {M : DigitScale ι} [Finite α]

structure RegisterBounds (x : FullRegister M α) : Prop where
  here : Here (marker M α) x
  tight : Tight x
  maxwell : Register.Maxwell M x
  liftable : Liftable x

theorem RegisterBounds.band {x : FullRegister M α} (h : RegisterBounds x) : Band 0 1 x :=
  h.here.band

/-- Controlled custody on a metric-closed set (within the normal class of the marker). -/
structure ClosedDomain (t : Set (FullRegister M α)) : Prop where
  regBounds {x} : x ∈ t → RegisterBounds x
  closed {x y} : (∀ n, x n ∈ t) → Here (marker M α) y → SqLim x y → y ∈ t

/-- Assembly node: propagation of custody. -/
class BoundsStable : Prop where
  regBounds_inf [StateSpace.Facts] [Microstates.Ready] {ι α : Type} {M : DigitScale ι} [Finite α] {x y : FullRegister M α} :
    RegisterBounds x → RegisterBounds y → RegisterBounds (x ⊓ y)
  /-- Stable custody domains for both sides of the projector. Used for making
  sure localization on a side does not degenerate along an iteration. -/
  regBounds_kept [StateSpace.Facts] [Microstates.Ready] {ι α : Type} {M : DigitScale ι} [Finite α]
      {s : RotationTree ι GaussianGL → Prop} {a b q m : FullRegister M α}
      (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
      (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
      ∃ t u : Set (FullRegister M α), ClosedDomain t ∧ ClosedDomain u ∧ a ∈ t ∧ b ∈ u ∧ q ∈ t ∧ m ∈ u ∧
        ∀ x ∈ t, ∀ y ∈ u,
          (fit s (pair a b) x y).1 ∈ t ∧ (fit s (pair a b) x y).2 ∈ u

export BoundsStable (regBounds_kept)

variable [BoundsStable]
variable {s : RotationTree ι GaussianGL → Prop} {a b q m : FullRegister M α}

theorem RegisterBounds.inf {x y : FullRegister M α} (hx : RegisterBounds x) (hy : RegisterBounds y) :
    RegisterBounds (x ⊓ y) :=
  BoundsStable.regBounds_inf hx hy

theorem regBounds_stop (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
    (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
    ∃ t : Set (FullRegister M α), q ∈ t ∧ (∀ x ∈ t, RegisterBounds x) ∧
      (∀ x ∈ t, (fit s (pair a b) x m).1 ∈ t) ∧
      ∀ x y, (∀ n, x n ∈ t) → Here (marker M α) y → SqLim x y → y ∈ t :=
  let ⟨t,_,et,_,_,_,hq,hm,k⟩ := regBounds_kept hs hw hf ha hb hq hm
  ⟨t, hq, fun _ => et.regBounds, fun x hx => (k x hx _ hm).1, fun _ _ => et.closed⟩

theorem regBounds_fit (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
    (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
    RegisterBounds (fit s (pair a b) q m).1 ∧ RegisterBounds (fit s (pair a b) q m).2 :=
  let ⟨_,_,et,eu,_,_,hq,hm,k⟩ := regBounds_kept hs hw hf ha hb hq hm
  ⟨et.regBounds (k q hq m hm).1, eu.regBounds (k q hq m hm).2⟩

end OAI.NumberTheory.Transcendence.Schanuel.Return
