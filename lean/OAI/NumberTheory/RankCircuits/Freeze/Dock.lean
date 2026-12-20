module

public import OAI.NumberTheory.RankCircuits.Freeze.Shuttle
public import OAI.NumberTheory.RankCircuits.Freeze.Seam
public import OAI.NumberTheory.RankCircuits.Crystal.Whirl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

@[internal] def thread (c : ℕˢ) (y : Strings E) : PadLine E :=
  ★[u := job E](Keys.thread u y c)

theorem mark_pad (c) (y : Strings E) :
    mark c y = padWave (thread c y) := by standardize; rfl

@[internal] def ribbon (ρ : Row) (Γ : Gamma E) (c : ℕˢ) (y : Strings E) : Line E :=
  icomp (thread c y) (padNotes ρ Γ)

theorem Displays.ribbon {ρ : Row} {A : Dial E} {Γ : Gamma E}
    (h : Displays A ρ Γ) (c y) :
    play (ribbon ρ Γ c y) = A.mat (mark c y) := by
  rw [mark_pad]; exact (h _).symm

variable (a : Duet) (Γ : Gamma E) (c : ℕˢ) (y : Strings E) (σ : (field E).Gal)

@[internal] def mooring : HPerm (Actor E) :=
  ★((Loom.reel a Γ).place y σ)

@[internal] def dock : ActorMat E :=
  ★((Loom.reel a Γ).insertion y c σ)

private theorem dock_std {r : Rack} {u : Job E} [Fintype (r.Actor u)]
    (a : StdDuet r) (Γ : Dot E → r.Cols) (y c σ) :
    (Loom.reel (u:=u) a Γ).insertion y c σ =
    Keys.pm _ ((Loom.reel a Γ).place y σ) *
      Rack.play (Keys.thread u y c ∘ Loom.readout (a.slot 0) Γ) := by
  rw [Keys.Reel.insertion_eq,Loom.play_horizontal]


theorem dock_eq :
    dock a Γ c y σ =
    (field E).pm (mooring a Γ y σ) * play (ribbon (duetRow a 0) Γ c y) := by
  standardize
  exact @dock_std _ _ _ (Fintype.ofFinite _) ..

@[internal] def swivel : Tone E :=
  ★[u := job E](u.strain σ)

@[internal] def drift : PadLine E :=
  ★[u := job E](fun p => Keys.threadTone u p (Keys.adjust u y σ⁻¹))

@[internal] def spoolWord : PadLine E :=
  drift y σ * thread c y

theorem mooring_split :
    (field E).pm (mooring a Γ y σ) =
      (field E).pm (spiral a (plain (swivel σ))) *
      play (icomp (drift y σ) (padNotes (duetRow a 0) Γ)) := by
  let s : HPerm (Actor E) :=
    ★[u := job E]((Loom.reel a Γ).hor (Keys.adjust u y σ⁻¹))
  have e : mooring a Γ y σ = spiral a (plain (swivel σ)) * s := by
    dsimp only [s]; standardize; rfl
  rw [e,NF.pm_mul]
  congr 1
  dsimp only [s]
  standardize
  exact (Keys.Reel.hor_wave _ _).symm.trans (Loom.play_horizontal ..).symm

theorem sky_assoc {k : NF} {I : Obj} [i : HFinite I] (A B C : k.mat I I) :
    A * B * C = A * (B * C) := by
  standardize with i
  classical
  let := Fintype.ofFinite I
  exact mul_assoc ..

theorem dock_split :
    dock a Γ c y σ =
      (field E).pm (spiral a (plain (swivel σ))) *
      play (icomp (spoolWord c y σ) (padNotes (duetRow a 0) Γ)) := by
  rw [dock_eq,mooring_split,sky_assoc,← play_mul]
  congr 2
  standardize; rfl

theorem dock_same {a b} (h : duetRow a 0 = duetRow b 0) :
    dock a Γ c y σ = dock b Γ c y σ := by
  rw [dock_split,dock_split,h]
  unfold spiral
  rw [spin_plain_eq _ _ _ h]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
