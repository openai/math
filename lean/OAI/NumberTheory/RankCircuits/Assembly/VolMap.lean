/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Height
public import OAI.NumberTheory.RankCircuits.WFlags.Dye
public import OAI.NumberTheory.RankCircuits.Flags.Descend

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace HX

theorem Obj.Flag.unitPt_onto {G : Scale} {κC : HX.Sig G} {C : HX G κC} (V : C.Obj) :
    Function.Surjective (fun F : V.Flag => F.unitPt) := by
  intro p
  obtain ⟨F,h⟩ := p.lift_raw
  exact ⟨F,h.eq⟩

namespace CutMap.Homothetic

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {X : C.Obj} {Y : H.Obj}
variable {f : CutMap X Y} {k : G.R} (hf : f.Homothetic k)
include hf

theorem unit_descends : X.unitView.Descends Y.unitView f := by
  intro F L x y
  rw [← X.unitView.read_eq_zero (X.unitView.small_over x y),
    ← Y.unitView.read_eq_zero (Y.unitView.small_over (x.map f) (y.map f)),
    X.read_unitView, Y.read_unitView]
  intro h
  have z := (div_eq_zero_iff.mp h).resolve_right X.volumeUnit_pos.ne'
  have e := hf.over F L
  rw [z,mul_zero] at e
  rw [le_antisymm e (Flag.over_nonneg ..),zero_div]

theorem map_unitPt (F) :
    hf.unit_descends.map F.unitPt = (f.map F).unitPt :=
  hf.unit_descends.map_project F F.fits_same


theorem owe (F L) (x) :
    (f.map F).owe (f.map L) x ≤ k * F.owe L x := by
  rw [Flag.owe_eq_val,Flag.owe_eq_val, ← f.map_shift]
  exact hf.over ..

variable (v : Y.volumeUnit = k * X.volumeUnit)
include v

theorem nowe (F L) (x) :
    (f.map F).nowe (f.map L) x ≤ F.nowe L x := by
  rw [Flag.nowe_eq,Flag.nowe_eq]
  apply (div_le_iff₀ Y.volumeUnit_pos).mpr
  rw [v, mul_comm k, ← mul_assoc, div_mul_cancel₀ _ X.volumeUnit_pos.ne', mul_comm _ k]
  exact hf.owe ..

theorem unit_owe (p q : X.unitView.Pt) (x) :
    (hf.unit_descends.map p).owe (hf.unit_descends.map q) x ≤ p.owe q x := by
  obtain ⟨F,rfl⟩ := Flag.unitPt_onto X p
  obtain ⟨L,rfl⟩ := Flag.unitPt_onto X q
  simp only [hf.map_unitPt]
  exact hf.nowe v ..
