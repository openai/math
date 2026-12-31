module

public import OAI.NumberTheory.Langlands.Price.IntegralBasic
public import OAI.NumberTheory.Langlands.Price.IntegralDegree
public import OAI.NumberTheory.Langlands.PairSamples
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Corner
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Transverse

/-! # A zeroth wallet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter


section Length

variable {C : Ac} [Abel C] [Measured C]

private lemma ses_of_len {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} (e : ExactA f g)
    (h : len C Y = len C X + len C Z) : ShortExactA f g := by
  have s := (len C).ker_add_rk g
  rw [← ExactA.iff_range.mp e,h] at s


  change (len C).rk f + _ = _ at s
  have both {a b c d : ℝ} (i : a+b=c+d) (j : a ≤ c) (k : b ≤ d) : a=c ∧ b=d :=
    by constructor <;> linarith only [i,j,k]
  obtain ⟨l,r⟩ := both s ((len C).rk_le_src f) ((len C).rk_le_tgt g)
  exact ⟨(len_faithful C).monic_of_rk l,e,(len_faithful C).epic_of_rk r⟩

lemma scales_unit {D : Ac} [Abel D] [Measured D] (F : AF C D)
    (l : ∀ X, len D (F X) = len C X)
    (e : ∀ {X Y Z} {f : Mor X Y} {g : Mor Y Z}, ShortExactA f g →
      ExactA (F.map f) (F.map g)) :
    F.Scales 1 where
  len_mul X := (l X).trans (one_mul _).symm
  nonneg := zero_le_one
  exact _ _ _ _ _ t := ses_of_len (e t) (by rw [l,l,l]; exact (len C).add t)

end Length

variable {M : Metal} {E : Ac.{0}} [Abel E] [Measured E] {H : AF M.C.triCat.ac E}

lemma zeroth_len (h : M.price.Zeroth H) {X} (p : M.ok X) :
    len E (H (M.C.triCat.pack X)) = M.price.mass X := by
  have l := (h.integral.low_iff (k := 0) (p := -1/2+1) (by norm_num) (by norm_num)).mp p.2
  have j : M.price.J 0 X = M.price.mass X :=
    (M.price.J_eq_mass_iff _).mpr (by simpa using l)
  have d : M.price.J 1 X = 0 :=
    M.price.J_eq_zero_iff.mpr (M.price.high_mono p.1 (by norm_num))
  rwa [h.J_zero,d,add_zero] at j



variable {T : Heart} (Y : Mint T)
  {F : Y.metal.C.Obj ⥤ M.C.Obj} (d : Y.metal.price.Display M.price F)

omit [Abel E] [Measured E] in
abbrev wallet (H : AF M.C.triCat.ac E) : AF T.C E :=
  Y.lift.seq ((Y.metal.price.heartIncl _).seq (d.exact.af.seq H))

lemma wallet_scales (g : Y.Good 1) (h : M.price.Zeroth H) : (wallet Y d H).Scales 1 := by
  apply scales_unit
  · intro X
    refine (zeroth_len h (X := F.obj (Y.up.obj X))
      ⟨d.high (Y.lift X).2.1,d.low (Y.lift X).2.2⟩).trans ?_
    exact (d.mass _).trans ((g.mass X).trans (one_mul _))
  · intro _ _ _ _ _ t
    exact h.exact (d.exact (triangle_up g t))

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
