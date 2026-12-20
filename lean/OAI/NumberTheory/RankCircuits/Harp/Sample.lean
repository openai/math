module

public import OAI.NumberTheory.RankCircuits.Harp.Note
public import OAI.NumberTheory.RankCircuits.Harp.Play
public import OAI.NumberTheory.RankCircuits.Spectral.Blue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open Igneous EC Square NSA

section

variable {k : NF} {I : Obj}

scoped instance : Pow k.K ℕˢ := ⟨fun x n => ★(x^n)⟩
scoped instance : Pow (I ⟶ᵢ k.K) ℕˢ := ⟨fun x n => ★(x^n)⟩

theorem row_pow (u : I ⟶ᵢ k.K) (n : ℕˢ) (p : I) : (u^n) p = u p ^ n := by
  standardize; rfl

end

@[internal] def Pick (E : Env) : Obj := ★[j := job E](Spectral.Test j)

variable {E : Env}

@[internal] def Blue (t : Pick E) := ★(Spectral.Test.Blue t)

@[internal] def pickRead (t : Pick E) : GridM E ⟶ᵢ (field E).K := ★(Spectral.Test.read t)

theorem pickRead_ne (t : Pick E) (p : GridM E) : pickRead t p ≠ 0 := by
  standardize; exact t.read_ne p

@[internal] def basicPick (E : Env) (s : Hy Bool) : Pick E :=
  ★[j := job E](Spectral.basic j s)

theorem basic_blue (E : Env) (s) : Blue (basicPick E s) := by
  standardize; exact Spectral.basic_blue _ _

instance : Nonempty (Pick E) := ⟨basicPick E (std true)⟩

@[internal] def dew (E : Env) : GridM E ⟶ᵢ (field E).K := ★[j := job E](j.drop)

private theorem drop_ne (j : Job E) (p : Grid j.d) : j.drop p ≠ 0 := by
  have h := j.drop_inf p j.incl
  intro h'
  rw [h',map_zero,norm_zero] at h
  exact not_le_of_gt zero_lt_one h

theorem dew_ne (E : Env) (p) : dew E p ≠ 0 := by standardize; exact drop_ne _ _

@[internal] def colorant (E : Env) (i : NoteTag) : GridM E ⟶ᵢ (field E).K :=
  ★[j := job E](
    Sum.elim (fun s => (Spectral.basic j s).read)
      (fun k => j.drop ^ (2^k.val:ℕ)) i)

@[internal] def noteLine (a : Note E) : Line E :=
  pluck (ifst a) (colorant E (isnd a))

@[internal] def probeLine (u : Rod E) (t : Pick E) : Line E :=
  pluck u (pickRead t)

@[internal] def tiltLine (u : Rod E) : Line E :=
  pluck u (dew E)

@[simp] theorem noteLine_probe (u : Rod E) (s) :
    noteLine (probeNote u s) = probeLine u (basicPick E s) := by standardize; rfl

@[simp] theorem noteLine_tilt (u : Rod E) (i) :
    noteLine (tiltNote u i) = tiltLine u ^ checkPower i := by standardize; rfl

theorem ringing_probe (u : Rod E) (t) : Ringing (probeLine u t) := by
  intro p; rw [probeLine,pluck_apply]; exact pickRead_ne _ _

theorem ringing_tilt (u : Rod E) : Ringing (tiltLine u) := by
  intro p; rw [tiltLine,pluck_apply]; exact dew_ne _ _

theorem Ringing.pow {u : Line E} (hu : Ringing u) (n : ℕˢ) : Ringing (u^n) := by
  standardize with hu; exact fun p => pow_ne_zero _ (hu p)

theorem ringing_note (a : Note E) : Ringing (noteLine a) := by
  rcases note_cases a with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · rw [noteLine_probe]; exact ringing_probe _ _
  · rw [noteLine_tilt]; exact (ringing_tilt _).pow _

/-- The active matrix of a letter. -/
abbrev noteMat (a : Note E) : ActiveMat E :=
  awaken E (play (noteLine a))

theorem full_note (a : Note E) : NF.Full (noteMat a) :=
  (awaken_clone E).full (ringing_note a).full

end OAI.NumberTheory.RankCircuits.Harp
