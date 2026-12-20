module

public import OAI.NumberTheory.RankCircuits.Freeze.Winder
public import OAI.NumberTheory.RankCircuits.Freeze.LoomPlot
public import OAI.NumberTheory.RankCircuits.Freeze.Query
public import OAI.NumberTheory.RankCircuits.Freeze.Flash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

abbrev Dial (E : Env) := Console E (Actor E)

abbrev Belt (E : Env) := fixed (Keys.Button E) ⟶ᵢ Pole

@[internal] def belt (Γ : Gamma E) (w : Pole := 0) : Belt E :=
  ★(Sum.elim Γ (fun _ => w))

@[internal] def reel (a : Duet) (Γ : Gamma E) : Dial E :=
  ★((Loom.reel a Γ).action)

@[internal] def strum (ρ : Row) (β : Belt E) : Dial E :=
  ★(Loom.harp ρ β)

@[internal] def notes (ρ : Row) (β : Belt E) : ToneSpace E ⟶ᵢ Sensor E :=
  ★(Loom.harpNotes ρ β)

theorem mat_strum (ρ : Row) (β : Belt E) (f : Wave E) :
    (strum ρ β).mat f = play (icomp f (notes ρ β)) := by
  standardize; exact (Loom.play_harp ..).symm

abbrev PadLine (E : Env) := KeysPad E ⟶ᵢ (field E).K

@[internal] def padWave (f : PadLine E) : Wave E :=
  ★[u := job E](f ∘ Keys.pad u)

@[internal] def padNotes (ρ : Row) (Γ : Gamma E) : ToneSpace E ⟶ᵢ KeysPad E :=
  ★(Loom.readout ρ Γ)

theorem padNotes_apply (ρ) (Γ : Gamma E) (p i) :
    padNotes ρ Γ p i = oneRow E ρ (Γ i) p := by standardize; rfl

@[internal] def Displays (A : Dial E) (ρ : Row) (Γ : Gamma E) : Prop :=
  ∀ f, A.mat (padWave f) = play (icomp f (padNotes ρ Γ))

theorem displays_reel (a : Duet) (Γ : Gamma E) :
    Displays (reel a Γ) (duetRow a 1) Γ := by
  intro f
  standardize
  exact (Loom.play_vertical_keys ..).symm

theorem displays_strum (ρ) (Γ : Gamma E) (w : Pole := 0) :
    Displays (strum ρ (belt Γ w)) ρ Γ := by
  intro f; rw [mat_strum]; standardize; rfl

@[internal] def padTest (c : ℕˢ) (v : Dir E) (t : Pick E) : PadLine E :=
  ★(fun p => Spectral.Test.read t (c • ∑ i, v i • p i))

theorem test_pad (c) (v : Dir E) (t) :
    test c v t = padWave (padTest c v t) := by standardize; rfl

theorem padTest_notes (ρ) (Γ : Gamma E) (c v t) :
    icomp (padTest c v t) (padNotes ρ Γ) =
      probeLine (c • oneRow E ρ (tracePole E Γ v)) t := by
  standardize
  funext p
  refine congrArg (Spectral.Test.read _) (congrArg (c • ·) ?_)
  change (∑ i, _ • Rack.oneRow _ _ p) = Rack.oneRow _ _ p
  simp only [Rack.oneRow_apply,Finset.sum_apply,Pi.smul_apply,
    Finset.sum_smul,smul_eq_mul,mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]

variable {A : Dial E} {ρ : Row} {Γ : Gamma E}

theorem Displays.test_mat (h : Displays A ρ Γ) (c v t) :
    A.mat (test c v t) =
      play (probeLine (c • oneRow E ρ (tracePole E Γ v)) t) := by
  rw [test_pad,h,padTest_notes]

theorem Displays.spool {A : Dial z.E} {Γ : Gamma z.E}
    (h : Displays A ρ Γ) (l c v t) :
    (spool (z:=z) l A).vertical (iconst _ (test c v t)) =
      sky (play (probeLine (c • oneRow z.E ρ (tracePole z.E Γ v)) t)) := by
  rw [spool_vertical,h.test_mat]

def flame (a : Duet) (Γ : Gamma z.E) : Torch z := spool (ifst a) (reel a Γ)

theorem flame_vertical (a : Duet) (Γ : Gamma z.E) (c v t) :
    (flame (z:=z) a Γ).vertical (iconst _ (test c v t)) =
      sky (play (probeLine (c • oneRow z.E (duetRow a 1) (tracePole z.E Γ v)) t)) :=
  (displays_reel _ _).spool ..

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
