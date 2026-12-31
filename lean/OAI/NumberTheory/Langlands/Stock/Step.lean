module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.UFrame.RankedFamily
public import OAI.NumberTheory.Langlands.UFrame.StorageUltra

/-!
# Stepping stock

Interface for taking a finite-mass ultraproduct on both the passive tensor hearts
and the active split categories. Cylinder calculus, control and movement evaluated
componentwise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {I : Type} (U : UFrame I) {H : I → Ac.{0}} [∀ i, Abel (H i)]
  [∀ i, Tensor (H i)] [∀ i, Measured (H i)]
  {S : I → Store.{0}} (W : ∀ i, Stock (H i) (S i))
  [Serre.Available.{0}] (h : ∀ i, (W i).F.Scales 1)

local notation "P" => U.ranked H
local notation "Q" => U.ranked fun i => C (W i)

/-- The underlying additive functor, exact and scale 1. -/
@[instance_reducible]
def Step.functor : AF (P).cat (Q).cat :=
  (P).sendFamily (Q) _ _ (U.pass_ranked _ h)

local notation "G" => Step.functor U W h

theorem Step.functor_scales : (G).Scales 1 :=
  (P).send_scales (Q) _ (U.pass_ranked _ h)

theorem Step.functor_map (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (G).map ((P).map X Y f) = (Q).map (G X) (G Y) (fun i => (W i).F.map (f i)) :=
  (P).sendFamily_map (Q) _ _ (U.pass_ranked _ h) X Y f

variable [∀ i, TensorMeasured (H i)]

structure Step where
  port : Porthole G
  ctrl : port.ten.Controller (U.store S)
  cyl_sub (X Y : (P).cat) (s : ∀ i, Sb ((W i).F (X.rep i))) :
    port.cyl Y ((Q).sub (G X) s) =
      (Q).sub (G (X ⊗ₒ Y)) (fun i => (W i).port.cyl (Y.rep i) (s i))
  wr_map (X Y Z : (P).cat) (f : ∀ i, (W i).arr (X.rep i) (Y.rep i)) :
    port.active.wr ((Q).map (G X) (G Y) f) Z =
      (Q).map (G (X ⊗ₒ Z)) (G (Y ⊗ₒ Z)) (fun i => (W i).A.wr (f i) (Z.rep i))
  wl_map (X Y Z : (P).cat) (f : ∀ i, (W i).arr (Y.rep i) (Z.rep i)) :
    port.active.wl X ((Q).map (G Y) (G Z) f) =
      (Q).map (G (X ⊗ₒ Y)) (G (X ⊗ₒ Z)) (fun i => (W i).A.wl (X.rep i) (f i))
  move_sub (m : ∀ i, (S i).Move) (X : (P).cat) (s : ∀ i, Sb ((W i).F (X.rep i))) :
    (ctrl.run (U.cls m)).wireSb ((Q).sub (G X) s) =
      (Q).sub (G X) (fun i => ((W i).ctrl.run (m i)).wireSb (s i))
  move_map (m : ∀ i, (S i).Move) (X Y : (P).cat) (f : ∀ i, (W i).arr (X.rep i) (Y.rep i)) :
    ctrl.stored.move (U.cls m) ((Q).map (G X) (G Y) f) =
      (Q).map (G X) (G Y) (fun i => (W i).stored.move (m i) (f i))
  sound : Sound { C := (Q).cat, F := G, port := port, ctrl := ctrl }
  map_surjective (X Y : (Q).cat) : Function.Surjective ((Q).map X Y)

namespace Step

variable {U W h} (R : Step U W h)

@[instance_reducible]
def stock : Stock (P).cat (U.store S) where
  C := (Q).cat
  F := G
  port := R.port
  ctrl := R.ctrl

instance : R.stock.Sound := R.sound

theorem scales : R.stock.F.Scales 1 := functor_scales U W h

theorem map (X Y : (P).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    R.stock.F.map ((P).map X Y f) = (Q).map (R.stock.F X) (R.stock.F Y)
      (fun i => (W i).F.map (f i)) := functor_map U W h X Y f

theorem supports_map (t : ∀ i, (S i).Region) (X Y : (P).cat)
    (f : ∀ i, (W i).arr (X.rep i) (Y.rep i))
    (hs : ∀ᶠ i in U.f, (W i).stored.Supports (t i) (f i)) :
    R.stock.stored.Supports (U.cls t) ((Q).map (R.stock.F X) (R.stock.F Y) f) := by
  change R.ctrl.stored.Supports _ ((Q).map (G X) (G Y) f)
  intro j k hjk
  obtain ⟨j, rfl⟩ := U.cls_surjective j
  obtain ⟨k, rfl⟩ := U.cls_surjective k
  rw [move_map, move_map]
  exact (Q).map_congr_ae _ _ ((hs.and ((U.store_agree S ..).mp hjk)).mono fun i e => e.1 e.2)

theorem lift (t : ∀ i, (S i).Region) (ht : (U.store S).Bank (U.cls t))
    (X Y : (P).cat) (f : R.stock.arr X Y)
    (hf : R.stock.stored.Supports (U.cls t) f) :
    ∃ g : ∀ i, (W i).arr (X.rep i) (Y.rep i),
      (∀ i, (W i).stored.Supports (t i) (g i)) ∧
      (Q).map (R.stock.F X) (R.stock.F Y) g = f := by
  classical
  obtain ⟨r, hr, hrt, hf'⟩ := hf.shrink
  obtain ⟨m, hm, hm', -⟩ := ht.fresh hr
  rw [sup_eq_right.mpr hrt] at hm'
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  have he : ∀ᶠ i in U.f, (S i).act (m i) ⊤ ≤ t i := by
    ultra at hm'
    exact hm'
  obtain ⟨g, rfl⟩ := R.map_surjective (G X) (G Y) f
  refine ⟨(fun i => if (S i).act (m i) ⊤ ≤ t i then (W i).stored.move (m i) (g i) else 0),
    fun i => ?_, Eq.trans ?_ (hf'.fix hm)⟩
  · dsimp only
    split
    · exact ((W i).stored.supports_move _ _).mono ‹_›
    · exact (W i).stored.supports_zero ..
  · refine Eq.trans ?_ (R.move_map m X Y g).symm
    exact (Q).map_congr_ae _ _ (he.mono fun i hi => ite_eq_left hi)

end Step

class StepLaw : Prop where
  exists_step {I : Type} (U : UFrame I) {H : I → Ac.{0}} [∀ i, Abel (H i)]
    [∀ i, Tensor (H i)] [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
    {S : I → Store.{0}} (W : ∀ i, Stock (H i) (S i))
    [Serre.Available.{0}] (h : ∀ i, (W i).F.Scales 1) [∀ i, (W i).Sound] :
    Nonempty (Step U W h)

def step [StepLaw] [∀ i, (W i).Sound] : Step U W h :=
  (StepLaw.exists_step U W h).some

end OAI.NumberTheory.Langlands.Stock
