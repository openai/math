module

public import Mathlib.Data.ZMod.Basic

/-!
# Two digit tiers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block

abbrev D (p b : ℕ) := ZMod (p ^ b)

variable {p : ℕ} {b f : ℕ}

def red {m : ℕ} (h : b ≤ m) : D p m →+* D p b := ZMod.castHom (pow_dvd_pow p h) _

def lo (b f : ℕ) : D p (b + f) →+* D p b := red (by omega)

def tailMod (b f : ℕ) : D p (b + f) →+* D p f := red (by omega)

def up (b : ℕ) : D p f →+ D p (b + f) :=
  ZMod.lift _ ⟨zmultiplesHom _ (p ^ b), by
    change (↑(p ^ f) : ℤ) • ((p : D p _) ^ b) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_pow, mul_comm, ← pow_add,
      ← Nat.cast_pow, ZMod.natCast_self]⟩

lemma up_intCast (x : ℤ) : up b (x : D p f) = p ^ b * x := by
  rw [up, ZMod.lift_coe, mul_comm]
  exact zsmul_eq_mul _ _

lemma lo_up (x : D p f) : lo b f (up b x) = 0 := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [up_intCast, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]

lemma mul_up (x : D p (b + f)) (y : D p f) :
    x * up b y = up b (tailMod b f x * y) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]

lemma exists_up {x : D p (b + f)} (h : lo b f x = 0) : ∃ y, up b y = x := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨j, rfl⟩ := h
  exact ⟨j, by rw [up_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_pow]⟩

/-- A tile section. -/
structure Section (p b f : ℕ) where
  rep : D p b → D p (b + f)
  lo_rep (x) : lo b f (rep x) = x

namespace Section

instance : Nonempty (Section p b f) :=
  ⟨fun x => (ZMod.intCast_surjective x).choose, fun x =>
    (map_intCast ..).trans (ZMod.intCast_surjective x).choose_spec⟩

variable [NeZero p] (S : Section p b f)

/-- Merge tiers, taking the high tier relative to tile representatives. -/
def merge : D p b × D p f ≃ D p (b + f) :=
  Equiv.ofBijective (fun w => S.rep w.1 + up b w.2)
    ((Fintype.bijective_iff_surjective_and_card _).mpr (by
      refine ⟨fun x => ?_, by rw [Fintype.card_prod]; simpa only [D, ZMod.card] using
        (pow_add p b f).symm⟩
      obtain ⟨y, h⟩ := exists_up (x := x - S.rep (lo b f x))
        (by rw [map_sub, S.lo_rep, sub_self])
      exact ⟨(lo b f x, y), eq_sub_iff_add_eq'.mp h⟩))

def hi (x : D p (b + f)) : D p f := (S.merge.symm x).2

lemma merge_apply (w : D p b × D p f) : S.merge w = S.rep w.1 + up b w.2 := rfl

lemma lo_merge (w : D p b × D p f) : lo b f (S.merge w) = w.1 := by
  rw [merge_apply, map_add, S.lo_rep, lo_up, add_zero]

lemma hi_merge (w : D p b × D p f) : S.hi (S.merge w) = w.2 := by
  rw [hi, S.merge.symm_apply_apply]

lemma split (x : D p (b + f)) : S.merge.symm x = (lo b f x, S.hi x) := by
  obtain ⟨w, rfl⟩ := S.merge.surjective x
  rw [S.merge.symm_apply_apply, lo_merge, hi_merge]

lemma rep_up (x : D p (b + f)) : S.rep (lo b f x) + up b (S.hi x) = x := by
  obtain ⟨w, rfl⟩ := S.merge.surjective x
  rw [lo_merge, hi_merge]
  rfl

lemma hi_add_up (x : D p (b + f)) (y : D p f) :
    S.hi (x + up b y) = S.hi x + y := by
  obtain ⟨w, rfl⟩ := S.merge.surjective x
  rw [hi_merge, merge_apply, add_assoc, ← map_add]
  exact S.hi_merge (w.1, w.2 + y)

end Section

lemma up_injective [NeZero p] : Function.Injective (up b (p := p) (f := f)) := by
  intro x y h
  obtain ⟨S⟩ := (inferInstance : Nonempty (Section p b f))
  exact congrArg Prod.snd (S.merge.injective
    (show S.merge (0, x) = S.merge (0, y) by simp only [S.merge_apply, h]))

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block
