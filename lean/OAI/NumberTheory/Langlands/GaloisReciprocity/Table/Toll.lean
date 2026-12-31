module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Blade
public import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Offset payment upon shrinking live axes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {t : Terrain} {R : Type} [CommRing R] {k : ℕ} {d : Desk t}

lemma wave_disjoint {s : Set (Fin k)} :
    Pen.w '' sᶜ ⊆ (active s)ᶜ := by
  rintro _ ⟨i,hi,rfl⟩
  simpa [active] using hi

lemma active_u (l : Set (Fin k)) : Pen.u ∈ active l := by simp [active]

namespace Blade.Sharp

variable {x : Blade R k d}

variable {c : Nat.Primes → ℤ → R} {r q o : ℝ} {l : Set (Fin k)}
  (a : x.Sharp c r l q o)

variable {M : Block R k} (hm : M ≤ block (active l))

@[simps] def toll : Blade R k d :=
  ⟨x.C, (a.X hm).symm.add⟩

lemma toll_flat : FlatKey d (a.toll hm).O :=
  a.flat.add (a.play.X M) rfl rfl

lemma toll_bell : Bell (a.toll hm).O.pos (o + spanLen M * q) :=
  a.add hm

variable [Finite R]

/-- Cash out a submodule M on axes being removed. -/
lemma shrink {s} (h : s ⊆ l) (hm' : M ≤ block (active s)ᶜ) :
    (a.toll hm).Sharp c r s q (o + spanLen M * q) := by
  let S := active s
  let B : Set (Pen k) := {.u}
  have uS : B ⊆ S := Set.singleton_subset_iff.mpr (active_u s)
  have b : M ≤ block Bᶜ := hm'.trans (block_mono (Set.compl_subset_compl.mpr uS))
  have le : block S ≤ block (active l) (R:=R) := block_mono (active_mono h)
  let fee := (a.X hm).symm
  refine
    { sound := a.sound
      play := a.play
      flat := a.toll_flat hm
      H := fee.comm_add a.H (a.sound.H_comm _)
      F := fee.comm_add a.F (a.sound.F_comm b)
      X := fun ha => fee.comm_add (a.X (ha.trans le)) (a.sound.X_comm S ha hm')
      bell := a.toll_bell hm
      add := ?_
      snap := ?_ }
  · intro A ha
    have d := (block_disjoint (R:=R) (disjoint_compl_left (a:=S))).mono hm' ha
    have z : (x.C.X ⊥).pos = 0 := Bell.eq_zero (by
      simpa using (show Bell _ (spanLen _ * q) from a.sound.X_bell ⊥))
    rw [toll_C,toll_O,Biscore.Comm.pos_add,fee.1.assoc (a.X (ha.trans le)).symm.1,
      a.sound.modular,d.eq_bot,z,add_zero,add_assoc, ← add_mul, ← spanLen_sup d]
    exact a.add (sup_le hm (ha.trans le))

  · intro v hv
    obtain ⟨C,snap,p,p',fc,uc⟩ := (a.mono h).snap v hv
    have e := snap.static Sᶜ hm' (not_not.mpr (active_u s))
      (by rw [compl_compl]; exact block_mono (waves_active _) hv)
    refine ⟨C,snap,p,p',fee.comm_add fc ?_, fee.comm_add uc ?_⟩
    · rw [← e]; exact p.F_comm b
    · rw [← e]; exact p.X_comm B le_rfl b

end Blade.Sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
