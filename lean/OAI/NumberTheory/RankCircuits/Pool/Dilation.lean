/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Weave.Tail

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.CutMap

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}

/-- Leakage dilation for volume units. -/
structure Dilation (f : CutMap V W) (d : G.R) : Prop where
  nonneg : 0 ≤ d
  leak (U T : V.Sub) :
    (f U).leak (f T) / W.volumeUnit ≤ d * (U.leak T / V.volumeUnit)

namespace Dilation
variable {f : CutMap V W} {d : G.R} (h : Dilation f d)
include h

variable (X Y : V.Flag)

theorem nowe (t : G.R) :
    (f.map X).nowe (f.map Y) t ≤ d * X.nowe Y t := by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val,← f.map_shift]
  layer s
  exact h.leak _ _

theorem nd₁ :
    (f.map X).nd₁ (f.map Y) ≤ d * X.nd₁ Y := by
  simpa only [Flag.nowe,Arena.Pt.d₁,Flag.nd₁,mul_add]
    using add_le_add (h.nowe X Y 0) (h.nowe Y X 0)

theorem ntail_sq (t : G.R) :
    (f.map X).ntail (f.map Y) t ^ 2 ≤ d * X.ntail Y t ^ 2 :=
  Arena.Pt.tail_sq_le_of_owe_le_mul _ _ _ _ h.nonneg _ (fun _ _ => h.nowe ..)

theorem nd_sq :
    (f.map X).nd (f.map Y) ^ 2 ≤ d * X.nd Y ^ 2 :=
  Arena.Pt.d_sq_le_of_owe_le_mul _ _ _ _ h.nonneg
    (fun _ _ => h.nowe ..) (fun _ _ => h.nowe ..)

theorem dim_upper (U : V.Sub) :
    (f U).dim / W.volumeUnit ≤ d * (U.dim / V.volumeUnit) := by
  simpa using h.leak U ⊥

theorem dim_lower (U : V.Sub) :
    (W.dim - (f U).dim) / W.volumeUnit ≤ d * ((V.dim - U.dim) / V.volumeUnit) := by
  simpa [Sub.leak] using h.leak ⊤ U

/-- Sharp length control for saturated volume units. -/
theorem dim (U : V.Sub) (w : W.volumeUnit = W.dim) :
    |(f U).dim / W.volumeUnit - U.dim / V.volumeUnit| ≤ d-1 := by
  have a := h.dim_upper U
  have b := h.dim_lower U
  have u : V.dim / V.volumeUnit ≤ 1 :=
    (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit
  have l : 0 ≤ U.dim / V.volumeUnit := div_nonneg U.dim_nonneg V.volumeUnit_pos.le
  have r : U.dim / V.volumeUnit ≤ 1 :=
    (div_le_one V.volumeUnit_pos).mpr (U.dim_le.trans V.dim_le_volumeUnit)
  rw [sub_div,←w,div_self W.volumeUnit_pos.ne',sub_div] at b
  generalize (f U).dim / W.volumeUnit = x, U.dim / V.volumeUnit = y, V.dim / V.volumeUnit = m at *
  have n := h.nonneg
  have : 1 ≤ d := by cash
  rw [abs_le]
  constructor <;> nlinarith

end Dilation
end OAI.NumberTheory.RankCircuits.HX.CutMap
