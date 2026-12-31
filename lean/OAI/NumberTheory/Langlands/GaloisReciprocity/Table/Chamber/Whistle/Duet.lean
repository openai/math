module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Singing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Charge
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit

/-!
# Snap shear
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Chamber

variable {t : Terrain} {d : Desk t} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {k : ℕ}

namespace Whistle
variable {C : Chamber R k d.F.Single} {c : Nat.Primes → ℤ → R} {r q : ℝ}
  (w : Whistle d C c r q)

lemma pivot {A : Zone t} (s) : Glides w.cmd A (C.pivot q s) (C.pivot q s) := by
  have : Finite (Block R k) := Finite.of_injective _ SetLike.coe_injective
  apply Glides.iInf
  intro B
  apply Glides.iInf
  intro hb
  have h : B ≤ block ({.u} : Set (Pen k))ᶜ := hb.trans (block_mono (by simp))
  have m := w.sound.F_comm h
  have m' := w.sound.X_comm _ le_rfl h
  exact Glides.inf
    (w.fixed (w.play.X _ (.inl ⟨_,rfl⟩)) (m'.1 _) (m.1 _))
    (w.fixed (w.play.X _ (.inr ⟨_,rfl⟩)) (m'.2 _) (m.2 _))

variable {C' : Chamber R k d.F.Single} (w' : Whistle d C' c r q)

def duet := w'.cmd.trans w.cmd.symm

variable {v} (h : C.Snap C' v)

include h

omit [Finite R] [Nontrivial R] in
lemma pivot_eq (q s) : C'.pivot q s = C.pivot q s := by
  have hv : wav v ∈ block ({.z,.j} : Set (Pen k))ᶜ := by
    intro i
    cases i <;> simp
  unfold Chamber.pivot hot cold
  refine iInf_congr fun B => iInf_congr fun hb => ?_
  rw [h.static _ hb (by simp) hv]

/-- The duet permutes all target test cuts, on the specified central sector
and up to relative errors tending to zero (for any fixed positive mass scale). -/
theorem turn_test (a u s) : Glides (w.duet w') (sectionOf c u)
    (C.test q a s) (C.test q (a + u • v) s) := by
  apply Glides.inf
  · have f := w'.pivot (A:=sectionOf c u) s
    rw [pivot_eq h] at f
    exact f.trans (w.pivot s).symm
  · refine Glides.iInf fun j => ?_
    have f := w'.sing a u j (q-s)
    rw [h.row,h.row,zero_smul,add_zero] at f
    exact f.trans (w.sing _ u j _).symm

end Whistle
end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
