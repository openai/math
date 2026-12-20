module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-! Relaxation laws in realification. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {a : R.Bundle X X'} {b : R.Bundle Y Y'}
variable {A B : W.Bundle}

namespace Link
variable (l : P.Link a A) [W.Sound]

/-- Normalization shift (value of the unnormalized relaxation at zero). -/
def bias (l : P.Link a A) : ℝ := P.bias₀ l.toSeed

theorem lower (U) {r : ℝ} (h : G.ofReal r ≤ₐ[2] a.d U) :
    ↑(r - l.bias) ≤ A.deg (l.cold.cut U) := by
  erw [l.matchCoat.degree]
  exact P.lower₀ l.toSeed U h

theorem attain {u : A.obj.Cut} {r : ℝ} (h : A.deg u = ↑r) :
    ∃ U, l.cold.cut U = u ∧ HasSt (a.d U) (r + l.bias) := by
  apply P.attain₀ l.toSeed
  exact (l.matchCoat.degree u).symm.trans h

theorem bias_nonneg : 0 ≤ l.bias := by
  have h := l.lower ⊥ (r:=0) (by simp [St.cast_zero]; try trop)
  simpa using h

theorem good {U} (h : a.d U ≼ 1) : A.Good (l.cold.cut U) := by
  have k := l.lower U (r:=sts (a.d U)) (((HasSt.ofReal G _).le (has_sts h)).mp le_rfl)
  exact ((WithBot.bot_lt_coe _).trans_le k).ne'


/-- Comparison even if source degree isn't limited below. -/
theorem bound (U) {r : ℝ} (h : A.deg (l.cold.cut U) ≤ ↑r) :
    a.d U ≤ₐ[2] G.ofReal (r + l.bias) := by
  by_contra he
  obtain ⟨c,hc,k⟩ := l.fits.upper
  have hx : a.d U ≼ 1 := by
    have := (HasSt.ofReal G (r+l.bias)).bdd
    trop only [k U,hc,he,this]
  have hs := has_sts hx
  have e := WithBot.coe_le_coe.mp ((l.lower U ((HasSt.le (HasSt.ofReal G _) hs).mp le_rfl)).trans h)
  exact he ((hs.le (HasSt.ofReal G _)).mp (sub_le_iff_le_add.mp e))

theorem mass_lower : a.vol ≤ₐ[2] G.ofReal (A.mass + l.bias) :=
  l.bound ⊤ (by simp [A.deg_top])

/-- Comparison when dropping negligible colength has no bonus
(e.g., finite uniform lower quotient slope). -/
theorem mass_exact
    (h : ∀ U : X.Sub, U.dim =ₐ[2] X.dim → a.d U ≤ₐ[2] a.vol) :
    HasSt (a.vol) (A.mass + l.bias) := by
  obtain ⟨U,e,k⟩ := l.attain A.deg_top
  have t := h U (((l.cold.st_len U).eq l.cold.st_vol).mp (by rw [e]; rfl))
  exact k.of_approx (by
    trop only [t,k,l.mass_lower])


theorem bias_zero (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) : l.bias = 0 := by
  obtain ⟨U,_,k⟩ := l.attain (u:=⊥) (r:=0) (by simp)
  rw [zero_add] at k
  exact le_antisymm ((k.le HasSt.zero).mpr (h U)) l.bias_nonneg

include l in
theorem deg_nonpos (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) (u) : A.deg u ≤ 0 := by
  by_contra! hp
  lift (A.deg u) to ℝ using (bot_le.trans_lt hp).ne' with r e
  obtain ⟨U,_,k⟩ := l.attain e.symm
  rw [l.bias_zero h, add_zero] at k
  exact hp.not_ge (WithBot.coe_le_coe.mpr ((k.le HasSt.zero).mpr (h U)))

theorem neutral (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) {U} (k : (0:G.R) ≤ₐ[2] a.d U) :
    A.Neutral (l.cold.cut U) :=
  le_antisymm (l.deg_nonpos h _) (by
    simpa [l.bias_zero h] using l.lower U (r:=0) (by simpa))

include l in
theorem semistable (h : ∀ U, a.d U ≤ₐ[2] (0 : G.R)) (k : (0:G.R) ≤ₐ[2] a.vol) :
    A.Semistable :=
  ⟨by simpa only [l.cold.cut_top] using l.neutral h (U:=⊤) k,l.deg_nonpos h⟩

end OAI.NumberTheory.ShaFiniteness.RCPortal.Link
