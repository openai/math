/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Rake

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {X Y : z.Z.Pt} {u : Line z.E}

variable {z} {i j : ℕˢ}

private lemma frac_eq_aux {K : Type} [Field K] [CharZero K] (a : K) (i j : ℕ)
    (hi : a + i ≠ 0) (hj : a + j ≠ 0) (hne : i ≠ j) :
    (a + ↑i)⁻¹ * (a + ↑j)⁻¹ = ((↑i - ↑j : K)⁻¹) * ((a + ↑j)⁻¹ + -(a + ↑i)⁻¹) := by
  have : (↑i - ↑j : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  field_simp
  ring

omit [z.Ukulele] in
lemma Safe.pair (s : z.Safe u i) (t : z.Safe u j) (ne : i ≠ j) :
    frac u i * frac u j = (Pattern.cast z.E i - Pattern.cast z.E j)⁻¹ *
      (frac u j + -frac u i) := by
  have a := s.ring; have b := t.ring
  standardize with a b ne
  funext x
  exact frac_eq_aux (u x) i j (a x) (b x) ne

omit [z.Ukulele] in
lemma dye_diff :
    Dyed (tileColor z.E) (Pattern.cast z.E i - Pattern.cast z.E j)⁻¹ := by
  standardize; intro a b _; rfl

lemma Safe.pair_sound (s : z.Safe u i) (t : z.Safe u j) (ne : i ≠ j)
    (h : Soft u) (mild : z.Gentle X)
    (l : z.spit X (frac u i) ≤ Y) (r : z.spit X (frac u j) ≤ Y) :
    z.sound (frac u i) (z.sound (frac u j) X) ≤ Y := by
  rw [← Arena.Obj.Iso.mul_apply,← z.sound_mul (s.inv h) (t.inv h),
    ← z.transmits_sound ((s.inv h).mul (t.inv h)),s.pair t ne]
  rw [z.spit_soft (s.inv h).soft] at l
  rw [z.spit_soft (t.inv h).soft] at r
  exact (mild.transmits dye_diff
    (((soft_cast _ s.size).sub (soft_cast _ t.size)).inv)).mul (r.1.add l.1.neg)

lemma noise_inv (v : Vivid u) :
    z.noise u⁻¹ X X = z.noise u X X := by
  rw [← z.spit_windfall, ← z.spit_windfall,z.spit_vivid v.inv,z.spit_vivid v,
    ← (z.sound u).tr (z.sound u⁻¹ X ⊔ X),
    Arena.Obj.Iso.map_sup,z.sound_inv v,Arena.Obj.Iso.apply_inv_apply,sup_comm]

lemma Safe.cost (s : z.Safe u i) (h : Soft u) (mild : z.Gentle X) :
    z.noise (frac u i) X X = z.noise u X X := by
  rw [frac,noise_inv (s.vivid h), ← z.spit_windfall,← z.spit_windfall,
    z.spit_add h (mild.transmits (dyed_cast _) (soft_cast _ s.size))]

end OAI.NumberTheory.RankCircuits.Archive
