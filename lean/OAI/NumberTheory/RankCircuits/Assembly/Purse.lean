/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Dance
public import OAI.NumberTheory.RankCircuits.Assembly.Invoice
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Board

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq St SQ Collision Ballet
variable {ε : ℝˢ} (p : Pace ε) (d : Recipe) (q : Strip)
local notation "ι" => z.main.G.ofReal
local notation "s" => q.slot ε
local notation "e" => z.main.G.res ε
local notation "obj" => z.main.X (q.slot ε)
local notation "body" => z.torque.body (q.slot ε) 0

variable {G : Gear z.rankR}


section
omit [PlaceAPI]

variable {H : Scale} {κC : HX.Sig H} {C : HX H κC} {V : C.Obj}

lemma scale_cancel (X : V.Flag) {a b : ℝˢ} {ma : H.Mod a} {mb : H.Mod b}
    (ap : 0 < a) (bp : 0 < b) (k : b * a = 1) :
    (X.scale a ma).scale b mb = X := by
  ext1 t
  rw [Flag.cut_scale bp, Flag.cut_scale ap,div_div, k, div_one]

end

/-- Body price, identified with Eng.price via value. -/
def rating (G : Gear z.rankR) {w : Slot} (X A : (z.main.X w).Flag) :=
  z.torque.energy w A + ι G.m / 2 * A.nd X ^ 2

/-- Score charged for changing A→B and comparator X→Y. -/
def tally (G : Gear z.rankR) (ε : ℝˢ) {w : Slot} (X Y A B : (z.main.X w).Flag) :=
  (rating G X A - rating G Y B) / z.main.G.res ε ^ 2

lemma rating_eq (G : Gear z.rankR) {w : Slot} (X A : (z.main.X w).Flag) :
    (rating G X A).val = Eng.price z.torque (std G.m) w X A := by
  unfold rating Eng.price
  rw [mul_div_right_comm]
  simp only [sq]
  rfl

include p

lemma tally_res (G : Gear z.rankR) {w : Slot} (X Y A B : (z.main.X w).Flag) :
    z.main.G.res
      ((Eng.price z.torque (std G.m) w X A - Eng.price z.torque (std G.m) w Y B)/ε^2) =
      tally G ε X Y A B := by
  rw [←rating_eq G,←rating_eq G,
    Scale.res_div ((rating G X A).mod.sub (rating G Y B).mod)
      (by trop only [p]) (by trop only [p]),
    Scale.res_pow (by trop only [p]),
    Scale.res_sub (rating G X A).mod (rating G Y B).mod,Scale.res_val,Scale.res_val]
  rfl

lemma unit_cost (G : Gear z.rankR) (X A : (obj).Flag) {m : z.main.G.Mod ε⁻¹} :
    Ballet.cost (body) ε G.m (A.scale ε⁻¹ m) (X.scale ε⁻¹ m) =
      rating G X A / (e)^2 := by
  have pos : 0 < z.main.G.res ε⁻¹ := by rtrop only [p]
  rw [Ballet.cost, Ballet.fee, Curve.Bundle.height,Curve.Bundle.dg_scale,
    Flag.nd_def,Flag.unitPt_scale,Flag.unitPt_scale,Arena.Pt.d_smul,max_eq_left pos.le,
    Scale.res_inv (by trop only [p]) (by trop only [p]),
    z.main.volumeUnit_X (by trop only [p.site q]),cast_div,cast_ofNat,rating, Setup.energy,
    ← Flag.nd_def]
  ring

omit [PlaceAPI]

lemma close_scale {H : Scale} {κC : HX.Sig H} {C : HX H κC} {V : C.Obj} (g : deskScale ≤ H)
    {X Y : V.Flag} (m : H.Mod ε⁻¹) :
    (X.scale ε⁻¹ m).nd (Y.scale ε⁻¹ m) ≺ 1 ↔ (X.nd Y).val ≺ ε := by
  rw [Flag.nd_def,Flag.unitPt_scale,Flag.unitPt_scale,Arena.Pt.d_smul,
    max_eq_left (by rtrop only [g,p]),←Flag.nd_def]
  constructor <;> intro h <;> rtrop only [g,p,h]
