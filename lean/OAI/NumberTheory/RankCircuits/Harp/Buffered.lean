/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Retune
public import OAI.NumberTheory.RankCircuits.Harp.PatternDrift
public import OAI.NumberTheory.RankCircuits.Harp.Duo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I C : NSA.Obj.{0}}
variable {c : ToneSpace z.E ⟶ᵢ C} {x : Book z.E I} {w : Weight I}
  {P Q : z.Z.Pt}

open ScaleSeq

/-- A low batch with tiny leakage at each nominal tilt offset. -/
structure Buffered (P : z.Z.Pt) (x : Book z.E I) (w : Weight I) : Prop where
  small : gS.Small I
  vivid : ∀ i, Vivid (x i)
  speed : ∀ i, gS.Mod (w i / tiltBudget)
  tiny : ∀ i, gS.Tiny (z.noise (x i) P (P.shift (topS.res (w i / tiltBudget)))).val

variable {z} {δ : ℝˢ}

private def factor (δ : ℝˢ) :=
  tiltBudget⁻¹ / δ

private def blocks (I : NSA.Obj.{0}) (δ : ℝˢ) (d : ℕˢ) :=
  hnceil (d*factor δ + 2*hcard I)

private theorem round {p c : ℝˢ} (np : 0 ≤ p) (nn : 0 ≤ c) (pos : 0 < δ) :
    p + c*δ ≤ hnceil (p/δ+c) * δ ∧
    hnceil (p/δ+c) * δ ≤ p + c*δ + δ := by
  standardize with np nn pos
  have a := mul_le_mul_of_nonneg_right (Nat.le_ceil (p/δ+c)) pos.le
  have b := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show 0 ≤ p/δ+c by positivity)).le pos.le
  rw [add_mul,div_mul_cancel₀ _ pos.ne'] at a
  rw [add_mul,add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at b
  exact ⟨a,b⟩

private theorem rounded {p c : ℝˢ} (np : 0 ≤ p) (nn : 0 ≤ c)
    (mp : gS.Mod p) (mc : gS.Mod c) (clr : Clear δ) :
    let m := (hnceil (p/δ+c) : ℝˢ)
    topS.Mod m ∧
    (topS.res m * topS.res δ).val =ₐ[gS.v] p ∧
    topS.res p + topS.res (c*δ) ≤ topS.res m * topS.res δ := by
  dsimp only
  have h := round np nn clr.1
  generalize (hnceil (p/δ+c) : ℝˢ) = x at *
  have a : x*δ =ₐ[gS.v] p := by trop
  have b : topS.Mod x := by trop
  rw [← Scale.res_mul b (by trop), ← Scale.res_add (by trop) (by trop)]
  rtrop

private theorem upgrade (clr : Clear δ) (i) (s : gS.Mod (w i / tiltBudget)) :
    topS.res (w i / tiltBudget) + topS.res δ ≤
      topS.res (inflate w (factor δ) i) * topS.res δ := by
  rw [inflate_apply,show w i * factor δ = (w i / tiltBudget) / δ by
    unfold factor; rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv];ring]
  simpa only [one_mul] using (rounded (by trop) (c:=1) (by trop) s (by trop) clr).2.2

private theorem budget [sm : gS.Small I] (clr : Clear δ) (d : ℕˢ)
    (s : gS.Mod (d / tiltBudget)) :
    topS.Mod (blocks I δ d) ∧
      (topS.res (blocks I δ d) * topS.res δ).val =ₐ[gS.v] d / tiltBudget := by
  unfold blocks
  rw [show d * factor δ = (d / tiltBudget) / δ by unfold factor; ring]
  have k := rounded (by trop) (c:=2*hcard I) (by trop) s (by trop [sm.mod]) clr
  exact ⟨k.1,k.2.1⟩

theorem near_fare (h : P.Near gS Q) {a b : topS.R}
    (e : a.val =ₐ[gS.v] b.val) (v : Line z.E) :
    (z.noise v P (P.shift a)).val ≤ₐ[gS.v]
      (z.noise v Q (Q.shift b)).val := by
  have n := z.noise_triangle v P (P.shift a) Q (Q.shift b)
  have t := (Q.shift b).owe_triangle (P.shift b) (P.shift a) 0 0
  rw [add_zero,Pt.owe_shift_shift,Pt.owe_shift (X:=P),Pt.owe_shift_right (X:=P),zero_add,
    Pt.owe_self,z.mass_Z] at t
  have d := h.d₁ (by rw [z.mass_Z]; rtrop)
  unfold Pt.d₁ at d
  rtrop

/-- Two-variable fare through gS with tiny offset leakage on all
low variables of the multi-affine frame. Deduces an upper bound on
leakage at *any* offset agreeing with numerator budget through gS. -/
theorem Buffered.fare (buf : z.Buffered P x w) (mild : z.Mellow c P) (fits : P.Fits gS)
    {a b v : Line z.E} {k l d n : ℕˢ}
    (va : Vivid a) (vb : Vivid b) (sv : Soft v)
    (mk : topS.Mod k) (ml : topS.Mod l)
    (buy : Buys (oneBook v) (score c (cable a b k l) x (permit w d))
      (score c (cable a b k l) x (permit w n)))
    (md : gS.Mod (d / tiltBudget)) (mn : gS.Mod (n / tiltBudget))
    {t : topS.R} (et : t.val =ₐ[gS.v] n / tiltBudget) :
    (z.noise v P (P.shift t)).val ≤ₐ[gS.v]
      d / tiltBudget + k*(z.noise a P P).val + 2 * (l*(z.noise b P P).val) := by
  have sm := buf.small
  obtain ⟨Y,δ,clr,near,hY,paid,save⟩ :=
    retune mild fits buf.vivid (fun i => topS.res (w i / tiltBudget))
      (fun i => by rtrop [buf.speed i]) buf.tiny
      (topS.legal_res_of_mod (by legal) (fun i => by trop [buf.speed i]))
  have bd := budget (I:=I) clr d md
  have bn := budget (I:=I) clr n mn
  have ff : 0 < factor δ := by unfold factor; trop
  have := sm.finite
  have g := cable_fare (τ:=topS.res δ) (w:=inflate w (factor δ)) va vb sv mk ml
    (sm.mono (by trop)) hY (by rtrop) buf.vivid
    (fun i => (paid i).mono le_rfl (Pt.shift_mono le_rfl (upgrade clr i (buf.speed i))))
    buy bd.1 (inflate_budget w ff d) bn.1 (inflate_budget w ff n)
  have less := near_fare (z:=z) near (et.trans bn.2.symm) v
  have ga := mul_le_mul_of_nonneg_left (save a va) (show 0 ≤ topS.res k by rtrop)
  have gb := mul_le_mul_of_nonneg_left (save b vb) (show 0 ≤ topS.res l by rtrop)
  xrtrop only [mk,ml,g,less,bd.2,ga,gb]

end OAI.NumberTheory.RankCircuits.Archive
