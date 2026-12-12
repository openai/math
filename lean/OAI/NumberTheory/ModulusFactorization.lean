module

public import OAI.NumberTheory.ModularRescaling

/-!
# Coordinates for a factored cyclic group

For a modulus `a * b`, combine reduction modulo `a` with the quotient of the natural
representative by `a`. These two coordinates recover the original residue.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory


structure ModulusFactorization (n : ℕ) where
  a : ℕ
  b : ℕ
  eq : a * b = n

namespace ModulusFactorization

variable {n : ℕ} (f : ModulusFactorization n)

lemma dvd : f.a ∣ n := ⟨f.b, f.eq.symm⟩

/-- Reduction modulo the first factor. -/
def residue : ZMod n →+* ZMod f.a :=
  ZMod.castHom f.dvd _

lemma surjective_residue : Function.Surjective f.residue := by
  intro x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨z, map_intCast _ _⟩

variable [NeZero n]

instance : NeZero f.a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) f.dvd⟩

instance : NeZero f.b :=
  ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) ⟨f.a, (mul_comm ..).trans f.eq |>.symm⟩⟩

lemma high_intCast (z : ℤ) :
    rescaleZMod f.b (z : ZMod n) = ↑(z / f.a) := by
  have : (n : ℝ) = f.b * (f.a : ℝ) := by exact_mod_cast ((mul_comm ..).trans f.eq).symm
  rw [rescaleZMod_intCast, this, ← div_div, div_self (Nat.cast_ne_zero.mpr (NeZero.ne _)), one_div,
    ← div_eq_inv_mul, Int.floor_div_natCast, Int.floor_intCast]

def combine (h : ZMod f.b) (l : ZMod f.a) : ZMod n :=
  ↑((f.a : ℤ) * h.val + l.val)

lemma residue_combine (h : ZMod f.b) (l : ZMod f.a) : f.residue (f.combine h l) = l := by
  simp [combine]

lemma high_combine (h : ZMod f.b) (l : ZMod f.a) :
    rescaleZMod f.b (f.combine h l) = h := by
  have ha : (f.a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne f.a
  rw [combine, f.high_intCast, add_comm, Int.add_mul_ediv_left _ _ ha, ← Int.natCast_ediv,
    Nat.div_eq_of_lt (ZMod.val_lt l)]
  simp

lemma up_intCast (z : ℤ) :
    rescaleZMod n (z : ZMod f.a) = f.b * (z : ZMod n) := by
  have : (n : ℝ) / f.a = ((f.b : ℤ) : ℝ) := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne _))]
    exact_mod_cast ((mul_comm ..).trans f.eq).symm
  rw [rescaleZMod_intCast, this, ← Int.cast_mul, Int.floor_intCast, Int.cast_mul, Int.cast_natCast]

lemma up_residue (x : ZMod n) : rescaleZMod n (f.residue x) = f.b * x := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, f.up_intCast]

lemma down_up (x : ZMod f.a) : rescaleZMod f.a (rescaleZMod n x) = x := by
  let g : ModulusFactorization n := ⟨f.b, f.a, (mul_comm ..).trans f.eq⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  have h : rescaleZMod n (z : ZMod f.a) = (↑((g.a : ℤ) * z) : ZMod n) := by
    rw [f.up_intCast, Int.cast_mul, Int.cast_natCast]
  rw [h, g.high_intCast, Int.mul_ediv_cancel_left]
  exact_mod_cast NeZero.ne g.a

lemma injective_up : Function.Injective (rescaleZMod n : ZMod f.a → ZMod n) :=
  (Function.LeftInverse.injective f.down_up)

end ModulusFactorization
end OAI.NumberTheory
