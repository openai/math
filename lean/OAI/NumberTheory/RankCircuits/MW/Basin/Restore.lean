/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Basin.Price

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Basin

open NSA Growth HX HX.Obj Square Cabinet Assembly
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} (B : Basin R)

variable {B} {u : C.Line} {X Y : B.Pt} {h : ℝ}

theorem carry_energy (a : C.Works u) (x : C.Loop) {t} (b : Blue t) (F) :
    R.energy x t (carry S u F) = R.energy x t F := by
  rw [Rotor.energy,carry,fee_move S.live a (C.quiet_probe _ x b)]
  rfl

theorem carry_pulse (a : C.Works u) (x b F) :
    R.pulse x b (carry S u F) = R.pulse x b F :=
  carry_energy a x (standard_blue ..) F

/-- Cooling: no pulse increases macroscopically. -/
def Cool (Z X : B.Pt) :=
  ∀ x b, R.pulse x b Z.flag ≤ₐ[2] R.pulse x b X.flag

theorem Paid.mod (p : Paid u X h) : S.height (carry S u X.flag) ≼ 1 := by
  unfold Paid at p; trop only [p,S.height_nn (carry S u X.flag)]

/-- A prox test from X with any paid comparison point Y. -/
theorem step (a : C.Works u) (X : B.Pt) (p : Paid u Y h)
    {t : C.G.R} (tn : 0 ≤ t) (m : t ≼ 1) :
    ∃ Z, Cool Z X ∧
      t*S.height (carry S u Z.flag) + sqDist Z.flag X.flag / 2 ≤ₐ[C.G.res C.u.v]
        t*S.height (carry S u Y.flag) + sqDist Y.flag X.flag / 2 := by
  obtain ⟨P,b,k,c⟩ := S.lens_u.walk B.mod_u B.nn (by rtrop only [m]) tn
    (show (carry S u X.flag).box B.c from Flag.Within.move _ X.box)
  have v := k _ (Y.carry u)
  rw [carry_sq] at v
  have n : 0 ≤ sqDist P (carry S u X.flag) := by rw [S.sd]; exact sq_nonneg _
  obtain ⟨Z,rfl⟩ := pull X b (u:=u) (by
    trop -triggers only [through v,tn,m,p.mod,(Y.sd X).bdd,S.height_nn P,n])
  rw [carry_sq] at v
  refine ⟨Z,fun x f => ?_,v⟩
  rw [← carry_pulse a x f Z.flag,← carry_pulse a x f X.flag]
  have blue := standard_blue C.E (std f)
  have d := c _ (free_probe S x blue)
  rw [fee_d₁ S.live (C.works_probe x blue),fee_d₁ S.live (C.works_probe x blue)] at d
  unfold Rotor.pulse Rotor.energy
  apply through (b:=C.G.res C.u.v)
  exact AlmostLE.mul_left_nonneg (by trop -triggers only [d]) R.pos.le (by rtrop)

/-- A price can be paid without raising any pulses. -/
theorem Price.pay (p : Price u X h) (a : C.Works u) :
    ∃ Z, dist X Z = 0 ∧ Paid u Z h ∧ Cool Z X := by
  obtain ⟨Y,d,p⟩ := p
  let t := max R.p⁻¹ (Y.flag.nd X.flag)
  have e : Y.flag.nd X.flag ≺ 1 := by
    trop only [((Y.nd X).eq .zero).mp ((dist_comm ..).trans d)]
  have b : 0 < t ∧ t ≺ 1 ∧ 1 ≼ₐ[C.G.res C.u.v] t := by unfold t; rtrop only [e]
  obtain ⟨Z,c,k⟩ := step a X p b.1.le (by trop -triggers only [b])
  rw [S.sd,S.sd] at k
  have small : (Y.flag.nd X.flag)^2 ≺ t := by
    unfold t; trop -triggers only [e,Arena.Pt.d_nonneg Y.flag.unitPt X.flag.unitPt,R.pos]
  refine ⟨Z,?_,Capped.down p ?_,c⟩
  · rw [dist_comm]; apply ((Z.nd X).eq .zero).mpr
    trop -triggers only [through k,p.mod,S.height_nn (carry S u Z.flag),b,e]
  xtrop -triggers only [k,b,small,t*(S.height (carry S u Z.flag)-S.height (carry S u Y.flag))]

theorem sell (B : Basin R) {x : C.G.R} (b : x ≼ 1) :
    ∃ h, HasSt x (B.rate*h) :=
  ⟨sts x / B.rate, by rw [mul_div_cancel₀ _ B.pos.ne']; exact has_sts b⟩

/-- Test a price by regular points for Moreau bounds. -/
theorem restore (a : C.Works u) (X : B.Pt) (t : ℝ) (pos : 0 < t) (p : Price u Y h) :
    ∃ Z k, Cool Z X ∧ Price u Z k ∧
      t*k + dist X Z ^ 2 / 2 ≤ t*h + dist X Y ^ 2 / 2 := by
  obtain ⟨Y',d,q⟩ := p
  have l := up_pos (K:=C.G.R) (div_pos pos B.pos)
  obtain ⟨Z,c,v⟩ := step a X q l.le (EmbedStd.bounded _)
  have w := ((Capped.mul q (.of_up _) l.le).add (Capped.st
    ((Y'.sd X).div (.ofNat 2) (by norm_num)))).down (through v)
  obtain ⟨k,s⟩ := B.sell (x:=S.height (carry S u Z.flag)) (by
    trop only [l,w,(Z.sd X).bdd,S.height_nn (carry S u Z.flag)])
  refine ⟨Z,k,c,Paid.price (.st s),?_⟩
  have r := w.back (((HasSt.of_up _).mul s).add ((Z.sd X).div (.ofNat 2) (by norm_num)))
  rw [dist_comm,dist_comm X Y,
    show dist Y X = dist Y' X by cash only [dist_triangle Y Y' X,dist_triangle Y' Y X,d,dist_comm Y Y']]
  simpa [← mul_assoc, B.pos.ne'] using r
