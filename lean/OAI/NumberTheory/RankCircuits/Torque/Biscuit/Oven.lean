/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Batter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


@[trop_unfold] def Oval (ε : ℝˢ) :=
  0 < ε ∧ ε ≺ 1 ∧ gS.Mod ε⁻¹

@[trop_unfold] def Oven (ε : ℝˢ) (s : Slot) :=
  Oval ε ∧ Batch ε⁻¹ s

variable [PlaceAPI] {z : Archive} {F : Cab z} {ε : ℝˢ} {s : Slot}
  {m : ℕˢ} {D : Rotor z.Spect m}

namespace Oven

variable (e : Oven ε s)
include e

omit [PlaceAPI] in
lemma good : s.Good gS := by xtrop

omit [PlaceAPI] in
lemma live : z.main.Live s := Ink.live e.good

omit [PlaceAPI] in
lemma mass : (z.main.X s).unitView.mass = 1 := by
  rw [mass_unitView, z.main.dim_X e.live, ← z.main.volumeUnit_X (by xtrop)]
  exact div_self (volumeUnit_pos _).ne'

omit [PlaceAPI] in
lemma wire : (z.helm s).Covers LoadsMat := z.wire e.live

variable (F)

abbrev topping (X : (z.main.X s).Flag) :=
  e.wire.send F.air.probe (X.scale 2)

abbrev cookie (X : (z.main.X s).Flag) :=
  e.wire.send F.air.probe (X.scale ε⁻¹)

lemma topping_box {X : (z.main.X s).Flag} (b : X.box 2) :
    (e.topping F X).box 4 :=
  e.wire.send_box _ ((b.scale _).mono (by norm_num))

lemma pair (A X : (z.main.X s).Flag) :
    (e.topping F A).npair (e.cookie F X) = 2 * z.main.G.res ε⁻¹ * X.npair A := by
  unfold topping cookie
  rw [e.wire.send_np e.mass,Flag.npair_comm]
  have p : 0 ≤ z.main.G.res ε⁻¹ := by xrtrop
  simp [Flag.npair,Flag.unitPt_scale,max_eq_left p]
  ring

lemma smear {A X : (z.main.X s).Flag} (b : A.box 2)
    {Y} (y : Blur Y (e.cookie F X)) :
    (e.topping F A).npair Y =ₐ[2] 2 * z.main.G.res ε⁻¹ * X.npair A := by
  rw [← e.pair F,Flag.npair_comm,Flag.npair_comm _ (e.cookie F X)]
  apply y.pair
  xrtrop only [(e.topping_box F b).nnorm (by xtrop only) (by norm_num)]


variable {F}

lemma gate_box (v : D.Valid s.t) :
    (D.gate F.torch s).box 2 :=
  (v.gate_box e.live _).mono (by linarith [v.a])

omit [PlaceAPI] in
lemma sorted_box (v : D.Valid s.t) (o) :
    (D.sorted z s o).box 2 :=
  (v.sorted_box e.live o).mono (by linarith [v.a])

lemma smear_diff {p q}
    (d : Discrepancy F p q ε⁻¹)
    {x w} (b : Butter F s D x w) (bill : hexp D.w ≼ₐ[ε⁻¹] 1)
    {o} (ho : hpFree D.strip o)
    {f} (g : Glaze z D o f) {c Y} (y : Blur Y (e.cookie F (wheat F s p D.k x f c))) :
    (e.topping F (D.gate F.torch s)).npair Y - (e.topping F (D.sorted z s o)).npair Y
      =ₐ[2] 2 * z.main.G.res ε⁻¹ * ((tack F s q D.k x).npair (D.gate F.torch s) -
                                       (tack F s q D.k x).npair (D.sorted z s o)) := by
  have l := e.smear F (e.gate_box (F:=F) b.1) y
  have r := e.smear F (e.sorted_box b.1 o) y
  have h : (2 * z.main.G.res ε⁻¹ * scraps F p q s D o x f c) ≺ 1 := by
    xrtrop only [e.1,d _ _ _ e.2 bill x w b o ho f g c]
  unfold scraps at h
  simp only [mul_sub] at h ⊢
  xtrop -triggers only [h,l,r]
