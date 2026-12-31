module

public import OAI.NumberTheory.Langlands.Price.IntegralRead
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PriceRay

/-!
# Cone defect from a positive reading
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory

variable {C : TriCat.{0}} {P : Price C}
    {W : Ac.{0}} [Abel W] [Measured W] {H : AF C.ac W}
    {x y z : C}

lemma len_of_positive (read : P.Zeroth H) (h : P.Icc 0 0 x) :
    len W (H (C.pack x)) = P.mass x := by
  have e := read.J_zero x
  rw [read.integral.J_one_eq_zero_iff.mpr h.1, add_zero] at e
  rw [← e]
  simpa [Price.J] using P.mass_lower_low h.2

private lemma re_zero (h : P.Icc 0 0 x) : (P.Z x).re = P.mass x := by
  rw [P.Z_pure h]
  simp

private lemma re_one (h : P.Icc 1 1 x) : (P.Z x).re = -P.mass x := by
  rw [P.Z_pure h]
  simp [ray_one]

private lemma span (h : P.Icc 0 1 z) (i : P.IsIntegral) :
    (P.Z z).re = 2 * P.J 0 z - P.mass z := by
  have t := P.cut 0 z
  have u := re_zero (P := P) ⟨(t.ge_of_ge h.1).2,t.low⟩
  have v : P.Ge 1 (P.upper 0 z) := by
    simpa using i 0 (P.upper 0 z) (by simpa using t.high)
  rw [P.add t.ext, Complex.add_re, u, re_one ⟨v,t.low_A h.2⟩, P.mass_cut 0 z]
  simp only [Price.J,Int.cast_zero,neg_zero]
  ring


theorem cone_defect (read : P.Zeroth H)
    {f : x ⟶ y} {g : y ⟶ z} (t : C.tri f g) (hx : P.Icc 0 0 x) (hy : P.Icc 0 0 y) :
    P.mass z - ‖P.Z z‖ ≤ 2 * (len W).sb (H.map (C.packMor f)).ker := by
  have h : P.Icc 0 1 z := by
    refine ⟨fun q lt => P.high_right t.ext (hy.1 lt) (hx.1 lt) (by linarith), ?_⟩
    obtain ⟨_,s⟩ := C.exists_susp x
    apply P.low_ext (t.ext.rot s) (P.low_mono hy.2 zero_le_one)
    simpa using (P.low_susp s).mpr hx.2
  let a := H.map (C.packMor f)
  have e := congrArg Complex.re (P.add t.ext)
  rw [Complex.add_re, re_zero hy, re_zero hx] at e
  have d := span h read.integral
  rw [read.J_zero_cone t (hx.1 (by norm_num)) (hy.1 (by norm_num))] at d
  have k := (len W).ker_add_rk a
  have c := (len W).sb_add_quot a.range
  rw [Length.rk] at k
  linarith [Complex.re_le_norm (P.Z z),len_of_positive read hx,len_of_positive read hy]

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
