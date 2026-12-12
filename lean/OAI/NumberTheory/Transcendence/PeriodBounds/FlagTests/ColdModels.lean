module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.NormalizedTiles

/-!
# Cold models

A cold model has an archimedean price ultralimit at each outer
index (B); in that inner ultralimit the charge ranges through
(0, step], tending to zero. Thus e.g. step=B^{-1/2} fixed,
charge λ→0. As a whole, such a model is itself just a cloud:
we give the furnace with the iterated ultrafilter, and thus can
take inputs both varying only with B and varying also with price/charge.
In particular **all** the OperatorBounds theory applies (*Arithmetic estimates* B1 through B5).

`RealizesProfile` is the condition of realizing the cold volume limit for
all fixed rational inputs (with arbitrary additive scores on the
columns). It will suffice for cold wire law and geometric calculations.
Of course for lexical we want a model also sampled according to
the specific guarantees in *Arithmetic estimates* B7.

Adapts Conjecture.Template.Close.PeriodDetection and OAI.NumberTheory.Transcendence.PeriodRelations.Score.ColdLimit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Tensor Tensor.Flat
open Filter Topology
open GHZ (Bin Tile)
open OAI.NumberTheory.Transcendence.PeriodRelations.Score

variable {ι : Type}

structure ColdModel (m : ValuedScale ι) where
  J : ι → Type
  inner : ∀ i, Ultrafilter (J i)
  side : ι → Side
  t : (Σ i, J i) → ℝ
  price : ∀ p, Thermal (t p)
  le_step (p) : t p ≤ m.step p.1
  zero (i) : Tendsto (fun j => t ⟨i,j⟩) (inner i) (𝓝 0)

namespace ColdModel

variable {m : ValuedScale ι} (b : ColdModel m)

/-- First the inner indices, then B. -/
def U : Ultrafilter (Σ i, b.J i) :=
  m.U.bind (fun i => (b.inner i).map (Sigma.mk i))

lemma eventually_iff {P : (Σ i, b.J i) → Prop} :
    (∀ᶠ p in b.U, P p) ↔ ∀ᶠ i in m.U, ∀ᶠ j in b.inner i, P ⟨i,j⟩ := .rfl

lemma follows : Tendsto (Sigma.fst : (Σ i, b.J i) → ι) b.U m.U :=
  fun _ h => b.eventually_iff.mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

@[implicit_reducible]
def burn : ChargeScale (Σ i, b.J i) where
  U := b.U
  eps p := m.step p.1
  eps_pos _ := m.step_pos _
  eps_zero := m.step_zero.comp b.follows
  step p := m.step p.1
  step_pos _ := m.step_pos _
  step_le _ := le_rfl
  bounded := ⟨1, fun _ => (one_mul _).symm.le⟩
  t := b.t
  t_pos p := (b.price p).tpos
  t_le := b.le_step

abbrev C : PriceSystem (Σ i, b.J i) :=
  .arch b.burn (fun p => b.side p.1) b.price

@[implicit_reducible]
def screen : Screen m where
  κ := Σ i, b.J i
  C := b.C
  atIndex := Sigma.fst
  follows := b.follows
  step _ := rfl
  field := le_top
  allows h := h.pos

abbrev bell (p : Σ i, b.J i) (d : Side) : VolumeData := ⟨_, b.price p, d⟩

/-- For recovery of volumes on another coefficient field, the
image of a fixed input on each sample may vary through
embedding. -/
def Melts (v : Profile) (R : Subfield ℂ)
    (σ : (Σ i, b.J i) → (ℂ →+* ℂ)) : Prop :=
  ∀ (i : ι) {X : Type} [Fintype X] [Nonempty X]
    (g : Gen X) (_hg : InMat R g.mat)
    (s : g.portLayout.port → ℝ) (_hs : IsScore g.portLayout.net s) (d : Side),
    Tendsto (fun j => ((voyage (σ ⟨i,j⟩) ⟨g,0⟩).gen.thaw (b.t ⟨i,j⟩) s).vol (b.bell ⟨i,j⟩ d))
      (b.inner i) (𝓝 (g.coldVolume v d s))

structure RealizesProfile (v : Profile) : Prop where
  tight : v.Tight
  conic : Conic v
  melts : b.Melts v ⊥ (fun _ => .id _)

variable {X : Safe m}

abbrev row (X : Safe m) : Safe b.C.mood := b.screen.row X

/-- From outer tracks to the cold lattice. -/
def showCold (x : Track X) : Ground b.C (b.row X) := x.showOn b.screen

variable (σ : (Σ i, b.J i) → (ℂ →+* ℂ))

/-- Same track played in each embedding. -/
@[implicit_reducible]
def send (x : Track X) : Track (b.row X) where
  tile p := voyage (σ p) (x.tile p.1)
  rad := (b.screen.play x).rad
  sites := (b.screen.play x).sites
  field _ := InMat.top

def showAt (x : Track X) : Ground b.C (b.row X) := (b.send σ x).lat b.C

end ColdModel
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
