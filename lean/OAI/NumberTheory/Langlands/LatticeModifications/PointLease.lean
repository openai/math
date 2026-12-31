module

public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.Jet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Point job in the sale book

A job `Lease` on a given capsule has its domain of allowable assays at
each displacement depth, and a forecast rank. A paid lease means
that the pressure envelope is as predicted. We quantify over **all**
macro or long depths (sequences bounded below by a positive constant);
the sale viewport width is a fixed positive multiple of this depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology
open scoped Ac

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}

/-- Macro or long width scale. -/
def Viewport.Macro {U : UFrame I} (v : Viewport U) : Prop :=
  ∃ b > 0, ∀ᶠ i in U.f, b ≤ v.width i

@[ext] structure Lease (_c : Capsule C sites) where
  area : ∀ i, ℝ → Set (sites i)
  r : ℝ → ℝ

namespace Lease

variable {c : Capsule C sites} (L : Lease c)

def job : PointJob C c.bundle where
  mass := c.mass
  unit := c.unit
  box i d := c.cut i '' L.area i d
  r := L.r

lemma positive (U) : L.job.Positive U :=
  .of_forall fun _ => ⟨c.mass_pos _, c.unit_pos _⟩

variable {U : UFrame I} (hc : c.Valid U) (v : Viewport U) (d j : ℝ)

def field : Set (Σ i, sites i) := {x | x.2 ∈ L.area x.1 (v.width x.1 * d)}

def sky : Set (U.Sky sites) := U.sees (L.field v d)

variable [Serre.Available.{0}]

def box :=
  (c.book hc v).book.surface.env (L.sky v d) (fun _ => j*d)

def HasBox : Prop :=
  (c.book hc v).book.surface.Forms (L.box hc v d j) (L.sky v d) (fun _ => j*d)

structure Paid : Prop where
  has : L.HasBox hc v d j
  len : rk (L.box hc v d j) = d * ∫ x in (0 : ℝ)..j, L.r x

/-- Fully paid lease at every positive aperture below `a`, with
recession jets. -/
structure Settled (a : ℝ) : Prop where
  continuous : ContinuousOn L.r (Set.Ico 0 a)
  mono : MonotoneOn L.r (Set.Ico 0 a)
  paid (v : Viewport U) (hv : v.Macro) {d : ℝ} (hd : 0 < d) {j : ℝ} (hj : j ∈ Set.Ioo 0 a) :
    L.Paid hc v d j
  witness {j : ℝ} (hj : j ∈ Set.Ioo 0 a) :
    ∃ K, L.job.JetCert U j K ∧ L.job.Strong U j K

variable {L hc v d j}

lemma HasBox.free (h : j*d ≤ 0) : L.HasBox hc v d j :=
  Surface.forms_env ⟨_, Surface.forms_free _ (fun _ _ => h)⟩

lemma box_free (h : j*d ≤ 0) : L.box hc v d j = ⊥ :=
  Surface.env_free _ fun _ _ => h

lemma HasBox.lower_to (h : L.HasBox hc v d j) {j' : ℝ} (hs : 0 ≤ (j-j')*d) :
    (c.book hc v).book.surface.Forms (lower ((j-j')*d) (L.box hc v d j))
      (L.sky v d) (fun _ => j'*d) := by
  simpa only [sub_mul, sub_sub_cancel] using Surface.Forms.lower h hs

lemma HasBox.down (h : L.HasBox hc v d j) {j' : ℝ} (hs : 0 ≤ (j-j')*d) :
    L.HasBox hc v d j' :=
  Surface.forms_env ⟨_, h.lower_to hs⟩

lemma HasBox.lower_box (h : L.HasBox hc v d j) {j' : ℝ} (hs : 0 ≤ (j-j')*d) :
    lower ((j-j')*d) (L.box hc v d j) = L.box hc v d j' :=
  (h.lower_to hs).env.symm
