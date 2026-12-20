/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Gate
public import OAI.NumberTheory.RankCircuits.MW.Basin.Restore
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Interface

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Basin Assembly
variable {P} {B : Basin R} {X Y : B.Pt}

theorem Fog.sd {F G : S.V.Flag} (h : Fog R F G) {c} (cap : R.Cap c)
    (x : F.box c) (y : G.box c) : sqDist F G ≺ₐ[R.B] 1 := by
  have m : C.G.Mod c := by trop only [cap.2,R.below]
  have t : (F.nd G)^2 ≤ _ * F.nd₁ G := (x.unitPt m).d_sq_le (y.unitPt m)
  rw [Flag.nd₁_eq,S.volume] at t
  unfold Fog at h
  have a : C.G.res c ≼ₐ[R.B] 1 := by rtrop only [cap.2]
  rw [S.sd]; trop -triggers only [t,h,a]

/-- Marked price on X. -/
def spot (P : Palette R ι) (W : Mark ι) (X : B.Pt) :=
  Price (P.gate W) X

def Reg (P : Palette R ι) (X : B.Pt) := P.Smooth X.flag

theorem cool (s : P.Reg X) (c : Cool Y X) : P.Reg Y :=
  fun L b => by trop -triggers only [c (P.loop L) b,s L b,R.pulse_nn (P.loop L) b Y.flag]

variable {W : Mark ι} {h : ℝ}

structure Cart (P : Palette R ι) (W : Mark ι) (X : B.Pt) (h : ℝ) : Prop where
  valid : Permits C W
  smooth : P.Reg X
  paid : Paid (P.gate W) X h

theorem cart (v : Permits C W) (g : P.Reg X) (p : P.spot W X h) :
    ∃ Y, dist X Y = 0 ∧ P.Cart W Y h ∧ Cool Y X :=
  let ⟨Y,n,p,c⟩ := Price.pay p (P.works v)
  ⟨Y,n,⟨v,cool g c,p⟩,c⟩

abbrev showFlag (P : Palette R ι) (W : Mark ι) (X : B.Pt) :=
  carry S (P.gate W) X.flag

theorem show_box (P : Palette R ι) (W) (X : B.Pt) :
    (P.showFlag W X).box B.c :=
  Flag.Within.move _ X.box

theorem Cart.ready (d : P.Cart W X h) (L) :
    R.Ready (P.loop L) (P.showFlag W X) where
  height := by unfold showFlag; trop -triggers only [d.paid.mod]
  pulse b := by
    rw [showFlag,carry_pulse (P.works d.valid)]
    trop -triggers only [d.smooth L b]

theorem Cart.hazy (d : P.Cart W X h) : P.Hazy X.flag := by
  have w := P.works d.valid
  have paid := d.paid.mod
  have r := rest S B.nn B.mod (P.show_box W X) (by unfold showFlag; trop -triggers only [paid])
  have s := r.move w.inv
  rw [play_inv S.live w,showFlag,carry,Iso.move_inv_move] at s
  refine fun L => ⟨s,fun b => ?_⟩
  have : R.p * C.fee S.s X.flag (C.basic (P.loop L) b) ≼ 1 := d.smooth L b
  trop -triggers only [this,R.high]

variable {L : Pole ι} {z : ι → ℝ}

theorem fog_push (d : P.Hazy X.flag) (v : Permits C W) (a : Allowed C z) (L) :
    Fog R (P.showFlag (W + push L z) X)
      (carry S (C.lamp (P.loop L) (P.ink z)) (P.showFlag W X)) := by
  have f := (d.push v a L).fog
  rw [play_mul S.live ((P.ink_mark a).works _) (P.works v),Iso.move_mul] at f
  exact f

/-- At a regular point an offer yields the kind of placement used for BG. -/
theorem place (v : Permits C W) (a : Allowed C z) (g : P.Reg X)
    (p : P.spot (W + push L z) X h) :
    ∃ Y : B.Pt, dist X Y = 0 ∧ ∃ F,
      R.Places (P.loop L) B.c (P.gate W) (P.ink z) Y.flag F ∧
      Capped (S.height F) (B.rate * h) := by
  obtain ⟨Y,d,c,_⟩ := cart (v.add (a.push L)) g p
  exact ⟨Y,d,P.showFlag _ Y,⟨P.ink_mark a,Y.box,P.show_box _ _,c.ready L,
    fog_push c.hazy v a L⟩,c.paid⟩

/-- Conversely the kind of placement obtained from a cart by brokers
makes for a new offer. -/
theorem Cart.moved (c : P.Cart W Y h) (d : dist X Y = 0)
    (a : Allowed C z) {F k}
    (m : R.Moved (P.loop L) B.c (P.ink z) (P.showFlag W Y) F)
    (p : Capped (S.height F) (B.rate*k)) :
    P.spot (W + push L z) X k := by
  have f : Fog R F (P.showFlag (W + push L z) Y) :=
    (Fog.trans m.near (fog_push c.hazy c.valid a L).symm)
  obtain ⟨Z,e,r⟩ := arrive Y (u:=P.gate (W + push L z)) m.box
    (by trop -triggers only [f.sd B.cap m.box (P.show_box ..)]) p
  exact ⟨Z,by cash only [dist_triangle X Y Z,d,e,dist_nonneg (x:=X) (y:=Z)],r⟩

/-- Quadratic upper split, for any pigment strength (including zero). -/
theorem split (br : R.Brokers)
    (v : Permits C W) (a : Allowed C z) (g : P.Reg X) (p : P.spot W X h)
    {J : ℝ} (r : Capped (R.pulse (P.loop L) false X.flag) J) :
    ∃ h₁ h₂, P.spot (W + push L z) X h₁ ∧ P.spot (W + push L (-z)) X h₂ ∧
      B.rate * (h₁ + h₂) ≤ 2*(B.rate*h + P.ρ*mass z*J) := by
  obtain ⟨Y,d,c,b⟩ := cart v g p
  have kz := P.ink_mark a
  obtain ⟨F,G,q⟩ := br _ B.cap kz (P.show_box ..) (c.ready L)
  have t : Capped (S.height F + S.height G) (2*(B.rate*h + P.ρ*mass z*J)) := by
    have l := through q.main
    unfold showFlag at l
    rw [carry_pulse (P.works v)] at l
    exact ((Capped.add c.paid ((r.down (b _ _)).mul (P.charge a) kz.le.1)).mul
      (.ofNat 2) (by norm_num)).down l
  have b : S.height F ≼ 1 ∧ S.height G ≼ 1 := by trop only [t,S.height_nn F,S.height_nn G]
  obtain ⟨h₁,s₁⟩ := B.sell b.1
  obtain ⟨h₂,s₂⟩ := B.sell b.2
  exact ⟨_,_,c.moved d a q.plus (.st s₁),
    c.moved d a.neg (by rw [map_neg]; exact q.minus) (.st s₂),
    by rw [mul_add B.rate]; exact t.back (s₁.add s₂)⟩
