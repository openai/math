module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Airwaves
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.ParAvion
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalShoot
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.ScreenLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Pale

/-!
# Beacon launch at any honest climate hub
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Rates EN _root_.Filter
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

open Terrain Point

namespace Lease

variable [Serre.Available.{0}] {I : Type} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites}

structure Serves (L : Lease c) (U : UFrame I) [U.CI] (u η : ℝ) : Prop where
  paid : ∃ hc, ∀ v : Viewport U, v.Macro → ∀ d > 0, L.Paid hc v d u
  sensor : ∃ k, L.job.Small U u k η ∧ L.job.Strong U u k ∧ L.job.Captures U u k η

end Lease

namespace Point.Beacon

variable {I : Type} {U : UFrame I} [U.CI]
  {o : Beacon B I} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {T : I → Terrain l y} {t : Terrain l y} {x : Badge → Chip} {k : I → MicroLens} {A : Badges}
  {j : ℕ} {f : Fleck (fun i => (T i).venue) j}

private lemma pale_cut :
    (o.capX (landX (pale ∘ T) t.pale x k) A).cut = (o.capX (landX T t x k) A).cut := by
  funext i P
  refine (o.vox i).weave.tuck_congr _ _ _ fun j _ => ?_
  change (o.vox i).signalCut _ _ _ (T i).pale.sched P j =
    (o.vox i).signalCut _ _ _ (T i).sched P j
  unfold Vox.signalCut
  split
  · exact congr (congrArg _ (funext (pale_songs (t := T i) P _ _ _))) rfl
  · rfl

private lemma unpale [Serre.Available.{0}] {u η}
    (h : (o.leaseX (landX (pale ∘ T) t.pale x k) A f).Serves U u η) :
    (o.leaseX (landX T t x k) A f).Serves U u η := by
  let L := o.leaseX (landX T t x k) A f
  let recut (tape : ∀ i, (T i).venue.Pose A.slots →
        (o.capX (landX T t x k) A).Cuts i) :
      Lease { o.capX (landX T t x k) A with cut := tape } := ⟨L.area,L.r⟩
  exact (congrArg (fun k => (recut k).Serves U u η)
    (pale_cut (o := o) (T := T) (t := t) (x := x) (k := k) (A := A))).mp h

variable [Serre.Available.{0}]
  {good : ∀ {I} (o : Beacon B I), S.Scope o.p → Prop}

theorem dispatch (waves : Airwaves good) (g : good o l)
    {K} (call : ∀ i, RollCall (o.out i) l o.tuner K)
    (fest : ∀ s : Study l I, ∀ᶠ W : ℚ in atTop, ∀ D : Dress,
      D.W = W → s.Wears D → s.Festival o D) :
    o.MailX l := by
  intro y U T t A j f x k a anchor ord slotA native light M jet u hu η pos
  obtain ⟨b,slot,leg,clim,fits⟩ := anchor
  obtain ⟨r,h⟩ := light
  let : U.CI := (jet.flight.big _ jet.fast.1).ci
  have slots : (insert b A.face).slots = {j} := by
    have e : A.face.slots = {j} := (Finset.image_image ..).trans slotA
    rw [Face.slots,Finset.image_insert,slot,← Face.slots,e]
    simp
  let study : Study l I := {
    U := U
    ci := inferInstance
    x := x
    k := k
    j := j
    y := y
    f := insert b A.face
    T := pale ∘ T
    t := t.pale
    blotter := f
    u := u
    pos := hu
    slots := slots
    ordinary := ord
    climate := clim.pale
    fits := fits.pale
    side := fun _ e => pale_false (e ▸ ord)
    sideT := fun _ _ e => pale_false (e ▸ ord)
    native := native
    root := r
    light := h
  }
  let play : Antenna S B b (insert b A.face) o.tuner := {
    I := I
    o := o
    l := l
    s := study
    hub := Finset.mem_insert_self ..
    sub := le_rfl
    tuned := rfl
    leg := leg
    drift := fun _ => 1
    still := tendsto_const_nhds
  }
  obtain ⟨E,sewn,w,fest,sensor⟩ :=
    play.impulse waves g call rfl (fest study) (Finset.subset_insert ..) M jet pos
  have served : (o.leaseX (landX T t x k) E.hull f).Serves U u η := unpale ⟨fest.paid,sensor⟩
  exact ⟨E.hull, sewn.sub.trans E.keep_sub, w.hull.trans slotA.symm,
    sewn.jet.flight, ⟨E.a,sewn.anchor,w.fastest⟩,
    clim.validX (E.hull_face.trans w.face).le sewn.jet.flight,
    served.paid,served.sensor⟩

end Point.Beacon

end OAI.NumberTheory.Langlands.LatticeModifications
