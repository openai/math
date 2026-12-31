module

public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.WD.Map
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.Param.Sp

/-! # Reading the longest string across comparisons -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

open Param HasTime

variable {k : Type} [Field k] [CharZero k]

private lemma mult_char (D : WD k W) (f : k →+* ℂ) (b : ℕ) (g : W) :
    ((D.map f).toParam.multSp (2*b)).char g =
      f ((q W : k) ^ ((b : ℤ) * deg g) * (D.top (2*b)).char g) := by
  rw [WD.multSp_toParam, char_twist, FRep.char_toParam, ← (D.map_top_iso _ _).char,
      FRep.char_map, map_mul, map_zpow₀, map_natCast]
  congr 1
  rw [time_eq]
  have : (q W : ℂ) = Complex.exp (Real.log (q W)) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast q_pos W)]
    norm_cast
  rw [this, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma sp_across {D : WD k W} {f : k →+* ℂ} {n : ℕ} (hn : Even n)
    (h : (D.map f).toParam = Param.sp 1 n) (f' : k →+* ℂ) :
    (D.map f').toParam = Param.sp 1 n := by
  obtain ⟨b, rfl⟩ := even_iff_exists_two_mul.mp hn
  have hd := congrArg dim h
  symm
  apply eq_of_le_of_dim_le
  · rw [sp_le_iff]
    apply le_of_eq
    ext g
    have e := mult_char D f b g
    rw [h, multSp_sp, ite_eq_left rfl] at e
    rw [mult_char, char_one]
    change 1 = _
    simpa using congrArg f' (f.injective (show f 1 = _ from (map_one f).trans e))
  · simpa [WD.r_map] using hd.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
