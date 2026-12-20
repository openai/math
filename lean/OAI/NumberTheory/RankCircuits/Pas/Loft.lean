/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Dust
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Spill
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}


variable {z : G.R} {X Y Z : V.Flag}

lemma unit_smul (X : V.Flag) (a : V.Aut) :
    (a • X).unitPt = V.unitView.act a X.unitPt :=
  by rw [Arena.Obj.act_eq,Flag.smul_eq,Flag.unitPt, Flag.unitPt,Arena.Obj.move_project]

lemma unit_leak (X Y : V.Flag) (f : V.End) :
    X.unitPt.leak f Y.unitPt = X.leak f Y / V.volumeUnit := by
  rw [Flag.unitPt,Flag.unitPt,Arena.Obj.leak_project]
  unfold Chart.read Chart.rel
  rw [show (Arena.Obj.jointUnit V.unitView V.unitView).unit = V.unitView.unit from max_self _]
  exact V.read_unitView _

lemma nd_smul (X Y : V.Flag) (a : V.Aut) :
    (a • X).nd (a • Y) = X.nd Y := by
  rw [Flag.nd,unit_smul,unit_smul,(V.unitView.act a).d]


/-- RMS distance negligible through z. -/
@[trop_unfold] def Mist (z : G.R) (X Y : V.Flag) := X.nd Y ≺ₐ[z] 1

namespace Mist

lemma refl (X : V.Flag) : Mist z X X := by
  unfold Mist Flag.nd
  rw [Pt.d_self]
  trop

lemma symm (h : Mist z X Y) : Mist z Y X := by
  unfold Mist Flag.nd
  rw [Pt.d_comm]
  exact h

lemma trans (h : Mist z X Y) (k : Mist z Y Z) : Mist z X Z := by
  trop only [h,k, Pt.d_triangle X.unitPt Y.unitPt Z.unitPt]

instance : Trans (Mist z) (Mist z) (Mist z (V := V)) := ⟨trans⟩

lemma smul (a : V.Aut) (h : Mist z X Y) : Mist z (a • X) (a • Y) := by
  unfold Mist; rw [nd_smul]; exact h

lemma mono (h : Mist z X Y) {w : G.R} (k : w ≼ₐ[z] 1) : Mist w X Y := by trop only [h,k]

end Mist


local notation "π₀" => QS 1000000
local notation "πr" => G.res (Q 1000000)

/-- A comfortable working flag box. Precision and normalization checks. -/
structure Loft (X : V.Flag) : Prop where
  le : π₀ ≤ G
  eq : V.volumeUnit = V.dim
  box : X.box (Q 1200)

/-- Tiny normalized leakage through Q1M. -/
def Bye (X : V.Flag) (f : V.End) := X.unitPt.leak f X.unitPt ≺ₐ[πr] 1

lemma Bye.of_cut (hx : Loft X) (f : V.End)
    (h : ∀ t, (f.image (X.cut t)).leak (X.cut t) / V.volumeUnit ≺ₐ[πr] 1) :
    Bye X f := by
  unfold Bye
  rw [unit_leak]
  suffices X.leak f X / V.volumeUnit =ₐ[πr] 0 by trop only [this]
  layer t

  by_cases l : t ≤ -Q 1200
  · left; simp [hx.box.low l]
  by_cases u : Q 1200 < t
  · left; simp [hx.box.high u]
  right
  exact ⟨by trop only [h t], by rtrop only [l,u,hx.le]⟩

lemma Bye.of_dust (hx : Loft X) {f : V.End} (hd : Dust f 1) :
    Bye X f := by
  unfold Dust at hd
  unfold Bye
  have b := X.unitPt.leak_add (f-1) X.unitPt 1
  rw [sub_add_cancel,show (1 : V.End) = Hom.id V by rfl,Pt.leak_id] at b

  have ow : X.unitPt.owe X.unitPt 0 = 0 := by simp [Pt.owe]
  rw [ow,add_zero,show Hom.id V = 1 by rfl,unit_leak X X (f-1)] at b
  have d := div_le_div_of_nonneg_right
    (Flag.Within.leak_le_rank (f-1) hx.box hx.box (by trop only [hx.le]) (by trop only [hx.le]))
    V.volumeUnit_pos.le
  rw [mul_div_assoc] at d
  rw [← hx.eq] at hd
  rtrop only [b,d,hd,hx.le,X.unitPt.leak_nonneg f X.unitPt]


lemma Loft.move (hx : Loft X) (a : V.Aut) : Loft (a • X) :=
  ⟨hx.le,hx.eq,hx.box.move _⟩

lemma Mist.of_d₁ {w : ℝˢ} (hw : Q 1300 ≤ w) (mw : w ≼ₐ[G.v] 1)
    (hx : Loft X) (hy : Loft Y)
    (e : X.nd₁ Y ≺ₐ[G.res w] 1) : Mist (G.res w) X Y := by
  have m : G.Mod (Q 1200) := by trop only [hx.le]
  rtrop only [hw,mw,hx.le,e,(hx.box.unitPt m).d_sq_le (hy.box.unitPt m)]

lemma move_nd₁ (a : V.Aut) (X : V.Flag) :
    (a • X).nd₁ X = 2 * X.unitPt.leak a.hom X.unitPt := by
  rw [Flag.nd₁,Pt.d₁,Arena.Obj.leak_eq_owe (V:=V.unitView) (W:=V.unitView) a rfl,unit_smul,Arena.Obj.act_eq]
  generalize Arena.Obj.move V.unitView V.unitView a rfl = u
  have h := (u X.unitPt).owe_neg X.unitPt 0
  rw [u.tr, neg_zero] at h
  cash only [h]


lemma Bye.mist (hx : Loft X) {f : V.Aut} (h : Bye X f.hom) :
    Mist πr (f • X) X :=
  Mist.of_d₁ (by trop) (by trop only [hx.le]) (hx.move f) hx (by
    unfold Bye at h; rw [move_nd₁]; trop only [h])

lemma dust_mist (hx : Loft X) {a b : V.Aut} (d : Dust a.hom b.hom) :
    Mist πr (a • X) (b • X) := by
  have e : Dust (b⁻¹ * a).hom (b⁻¹ * b).hom := d.mul_left _
  rw [inv_mul_cancel,Iso.hom_one] at e
  simpa only [← mul_smul,mul_inv_cancel_left] using (Bye.mist hx (.of_dust hx e)).smul b

end OAI.NumberTheory.RankCircuits.Pas
