module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Garnish

/-!
# Criterion relating vertical and horizontal jets

We work at positive yaw and an aperture allowing a family of plaques.
Vocabulary:
* Epoch: the speed limit at a fixed design choice.
* Year: the outer filter combining epochs.
* Film: clip to the given final width, in the speed-limit picture.
* Displacement: envelope on a fee prescription. Use this criterion with
  evidence of fee validity and Forms (the envelope universal property); these
  are handled in Glimmer.
* Joint displacement: join over the family *before* clipping.

`Glows` requires that, **taking the limit of films within each epoch**, we
approximate the given subspaces on the year. Terrain is stationary throughout.

`Relay` is a solver for this criterion: it takes numerical information
about displacement plus hypotheses on horizontal cuts, and verifies the cuts
give (by specialization from a join) subspaces satisfying `Glows`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Observance

open CategoryTheory.Langlands
open Filter Supply KH Filigree Inspector
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {I ι : Type} [Fintype ι] {U : UFrame I} {y : ℕ → S.QuakeShape}

abbrev Dispatch (o : Outpost B) (S : FieldSetup F) (I : Type) :=
  I → ∀ w, o.Cuts S w

abbrev Passage (o : Outpost B) (S : FieldSetup F) (I : Type) (h : ℝ) :=
  I → ∀ w, Sb (win h (o.bundle S w))

def Ascends {α : Type*} [Preorder α] [TopologicalSpace α] (L : ℕ+ → α) (a : α) : Prop :=
  Monotone L ∧ Tendsto L atTop (𝓝 a)

abbrev CloudPic (x : Dose o l) (r : Viewport x.U) :=
  (x.cap.sound r).Pic (x.cap.bus r)

/-- Widen into the viewport. (Only used at unit scale, through epochs.) -/
def expandAt (x : Dose o l) (r : Viewport x.U) (h : ℝ)
    (v : Passage o S x.I h) (i : x.I) : Sb (x.cap.bus r i) :=
  if wh : h ≤ r.W i then
    (up (o.bundle S (x.word i)) wh).push (v i (x.word i))
  else ⊥

def jointFee (j : ℕ) (b : ℚ) (P : ι → Province l) (u : ∀ s, Gallery (P s))
    (x : Dose o l) (H : x.cap.Valid x.U) (r : Viewport x.U) (n : ℕ+) :
    CloudPic x r :=
  Finset.univ.sup fun s => KH.displacement (P s) j H r ((b : ℝ) • (u s).fee n)

/-- Through one epoch, at tolerance ε. -/
def Reflects (j : ℕ) (b : ℚ) (P : ι → Province l) (u : ∀ s, Gallery (P s))
    (x : Dose o l) (h : ℝ) (v : Passage o S x.I h) (ε : ℝ) : Prop :=
  (∃ r : Viewport x.U, ∀ i, r.width i = 1) ∧
  ∃ H : x.cap.Valid x.U, ∀ r : Viewport x.U, (∀ i, r.width i = 1) →
    ∃ J V : CloudPic x r,
      Ascends (fun n => (jointFee j b P u x H r n).film h) J ∧
      (x.cap.sound r).Shows (expandAt x r h v) V ∧
      dist V J ≤ ε

variable (o) in
/-- Geometric jet assay, outer frame word w. At zero yaw the
displacement convention is simply zero. -/
structure Glows (d : Deck U) (t : Terrain l y) (f : Face) (j : ℕ)
    (b : ℚ) (w : I → Sigils) (P : ι → Province l) (u : ∀ s, Gallery (P s))
    (h : ℝ) (v : Passage o S I h) : Prop where
  yaw : 0 ≤ b
  year : OpenYear d f 1 0 w
  zero : b = 0 → Tendsto (fun i => rk (v i (w i)) / t.unit B.gears (w i)) U.f (𝓝 0)
  lit : 0 < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
      Reflects j b P u (stayDose (o := o) d t i A z) h v ε

section Solver

variable {g : Rise l Unit}

/-- Balance and mint wages needed from a horizontal cut, at positive yaw. -/
structure Hours (d : Deck U) (t : Terrain l y) (j : ℕ)
    (b : ℚ) (w : I → Sigils) (a : District g) (k : Dispatch o S I) : Prop where
  balanced : a.Balanced (o := o) U (fun _ => t) b (w := w) (fun i => k i (w i))
  earns {M : Type} (p : Coffer g M) : a.Cut p → ∀ m,
    ∃ l' : Dispatch o S I,
      WaxYears (o := o) d (fun _ => t) ((p.mint m).fleck _ j) b
        (w := w) (fun i => l' i (w i)) ∧
      Tendsto (fun i => gap (l' i (w i)) (k i (w i)) / t.unit B.gears (w i)) U.f (𝓝 0)

/-- Length realization and approximation at one depth index.
(The solver needs this index fixed across epochs, for each tolerance.) -/
def Spark (a : ι → District g) (j : ℕ)
    (b : ℚ) (P : ι → Province l) (u : ∀ s, Gallery (P s))
    (x : Dose o l) (h : ℝ) (n : ℕ+) (ε : ℝ) : Prop :=
  ∀ (H : x.cap.Valid x.U) (r : Viewport x.U), (∀ i, r.width i = 1) →
    let L (m : ℕ+) := (jointFee j b P u x H r m).film h
    ∃ J : CloudPic x r, Ascends L J ∧
      |rk J - h * ∑ s, x.wage (a s) b x.t| ≤ ε ∧
      dist J (L n) ≤ ε

variable (o) in
/-- Snapshot input to the positive-yaw solver. -/
structure Tide (D : Daylight S) (G : Legend.Patch l)
    (d : Deck U) (t : Terrain l y) (f : Face) (j : ℕ)
    (b : ℚ) (w : I → Sigils) (a : ι → District g)
    (P : ι → Province l) (u : ∀ s, Gallery (P s)) : Prop where
  yaw : 0 < b
  sound (s) : (a s).Sound D G
  shows (s) : (a s).Shows G (u s)
  year : OpenYear d f 1 0 w
  ci : ∀ᶠ i in U.f, (d.epoch.inn i).CI
  valid :
    ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
      let x := stayDose (o := o) d t i A z
      x.cap.Valid x.U
  tested (s) : ∃ K q, ∀ᶠ i in U.f, ∀ A z,
    Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
      Tested (a s) K f j q b (stayDose (o := o) d t i A z)
  spark (h : ℝ) : 0 < h → ∀ ε : ℝ, 0 < ε → ∃ n,
    ∀ᶠ i in U.f, ∀ A z, Filigree.Ticket (d.epoch.inn i) f 1 0 w A z →
      Spark a j b P u (stayDose (o := o) d t i A z) h n ε

variable (o l)

/-- Solver over any Clinic, with assay uniqueness. -/
structure Relay : Prop where
  pin {I ι : Type} [Fintype ι] {U : UFrame I} {d : Deck U}
      {y} {t : Terrain l y} {f j b w} {P : ι → Province l} {u h v v'} :
    Glows o d t f j b w P u h v → Glows o d t f j b w P u h v' →
    Tendsto (fun i => rdist (v i (w i)) (v' i (w i)) / t.unit B.gears (w i)) U.f (𝓝 0)
  glow {D : Daylight S} {G : Legend.Patch l} {I ι : Type} [Fintype ι]
      {U : UFrame I} {d : Deck U} {y} {t : Terrain l y} {g : Rise l Unit}
      {f j b w} {a : ι → District g} {P u} {k : ι → Dispatch o S I} :
    Clinic o D G → Tide o D G d t f j b w a P u →
    (∀ s, Hours (o := o) d t j b w (a s) (k s)) →
    ∀ h : ℝ, 0 < h → Glows o d t f j b w P u h
      (fun i s => genRed h (Finset.univ.sup fun m => k m i s))

end Solver

end OAI.NumberTheory.Langlands.LatticeModifications.Observance
