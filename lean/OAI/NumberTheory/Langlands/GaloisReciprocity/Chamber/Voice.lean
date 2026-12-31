module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bank
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Voice: Gaussian endpoint velocity API

A read is typically a velocity in a limiting slot or aperture. This file records
the interface to the static and dynamic marker velocity algebra. Only piecewise static Gaussian endpoint probes
are used; there needn't be a decomposition into pieces in the limiting lattice.
An individual `Voice` is for a fixed final slot or aperture but encompasses
readings at any of its pitches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Filter ProbabilityTheory
open scoped Topology

variable {I : Type}

/-- Physical workspaces. -/
structure Rig (U : UFrame I) (R : Type) [CommRing R] (ι : Type) where
  bank : I → Bank R ι

variable {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]

namespace Rig
instance : CoeFun (Rig U R ι) (fun _ => I → Bank R ι) := ⟨bank⟩

variable (b : Rig U R ι)

/-- Requests and their lifts. -/
abbrev Sensor := ∀ i, (b i).Sensor
abbrev Kick := ∀ i, (b i).Kick
abbrev Auto := ∀ i, (b i).Auto
abbrev End := ∀ i, (b i).End
abbrev Marker := ∀ i, (b i).S.Flag (b i).Mkr

def marker (D : b.Marker) : b.End := fun i => (b i).marker (D i)
def hidden (t : ℝ) : b.End := fun i => (b i).hidden t
def move (e : b.Auto) (D : b.End) : b.End := fun i => (b i).move (e i) (D i)

section
variable [DecidableEq ι]
def axis (j : ι) (t : ℝ) : b.End := fun i => (b i).axis j t
def row (j : ι) (r : b.Sensor) : b.End := fun i => (b i).row j (r i)
def col (j : ι) (q : b.Kick) : b.End := fun i => (b i).col j (q i)
end

/-- Centered Gaussian score, same law on all panes. -/
def Gauss (D : b.End) (v : ℝ) : Prop :=
  ∃ s : I → ℝ, Tendsto s U.f (𝓝 v) ∧
    ∀ᶠ i in U.f, 0 ≤ s i ∧ ∀ j, (D i j).law = gaussianReal 0 (s i).toNNReal

/-- A uniform asymptotic lower bound for the pairing on each pane. -/
def PairLower (D E : b.End) (c : ℝ) : Prop :=
  ∀ d < c, ∀ᶠ i in U.f, ∀ j, d ≤ (D i j).pair (E i j)

/-- Hidden and marker temperatures properly normalized. -/
structure Rates (r : ℝ) : Prop where
  hidden : Tendsto (fun i => (b i).hiddenRate) U.f (𝓝 r)
  marker : Tendsto (fun i => (b i).markerRate) U.f (𝓝 1)

end Rig

/-- Voice interface: reading the velocity of a Gaussian endpoint, and action
of marker substitutions. The metric pairing is allowed to increase.
Only a subfamily of probes need be backed by the limiting arithmetic
(indicated by `ok`); laws apply to these backed Gaussian probes.
The voice is in probability normalization (top rank 1). -/
structure Voice (b : Rig U R ι) (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] where
  ok : b.End → Prop
  out : b.End → Score2 L
  act : b.Auto → RankHom L L
  scale (g) : (act g).scale = 1
  rank : rk (⊤ : L) = 1

  ok_const {D : b.End} : (∀ i s t, D i s = D i t) → ok D
  ok_move (g) {D} : ok D → ok (b.move g D)
  ok_scale (t : ℝ) (ht : 0 ≤ t) {D v} : ok D → b.Gauss D v →
    ok (fun i s => (D i s).scale t)
  ok_add {D E v w c} : ok D → ok E → b.Gauss D v → b.Gauss E w →
    b.PairLower D E c → (out D).pair (out E) = c →
    b.Gauss (D+E) (v + w + 2*c) → ok (D+E)

  law {D v} : ok D → b.Gauss D v → (out D).law = gaussianReal 0 v.toNNReal
  gain {D E v w c} : ok D → ok E → b.Gauss D v → b.Gauss E w →
    b.PairLower D E c → c ≤ (out D).pair (out E)
  act_ge (g) {D v} : ok D → b.Gauss D v →
    ∀ t, act g ((out D).ge t) = (out (b.move g D)).ge t

namespace Voice
variable {b : Rig U R ι} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  (V : Voice b L)

/-- Twins rule for markers with specified fresh-marker bath.
Marker endpoints giving the same initial motion, even for one positive
time, must give the same read. -/
def Twins (bath : b.Marker) : Prop :=
  ∀ {D E v w}, b.Gauss (b.marker D) v → b.Gauss (b.marker E) w →
  ∀ t : ℝ, 0 < t →
    (∀ᶠ i in U.f, bath i + (D i).scale t = bath i + (E i).scale t) →
    V.out (b.marker D) = V.out (b.marker E)


/-- Opposite marker temperatures which are flat with the bath:
the read must retain opposition. -/
def Safe (bath : b.Marker) : Prop :=
  ∀ {D E v w}, b.Gauss (b.marker D) v → b.Gauss (b.marker E) w →
  (∀ᶠ i in U.f, D i + E i = 0 ∧ (D i).pair (bath i) + (E i).pair (bath i) = 0) →
  V.out (b.marker D) + V.out (b.marker E) = 0

end Voice
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
