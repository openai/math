/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Desk.Balance
public import OAI.NumberTheory.RankCircuits.MW.Kite.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Desk

open NSA Growth HX HX.Obj Square Square.Curve
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [C.Compact]
variable {t : Roof G} {W : Curve C H t} [W.Graded]
variable {D : Desk W} {X : C.Obj}
open scoped Bounds

namespace Label
variable (A : D.Label X)

structure Home : Prop where
  size : D.len (⊤ : X.Sub) = 1
  balanced : A.Balanced 0

def excess (U : X.Sub) := A.deg U - A.deg ⊤ * D.len U
@[legal] theorem legal_excess : Legal (fun {X} => @excess G _ C _ H t W D X) := by
  unfold excess; legal

attribute [rich_unfold] len delta
attribute [rich_side] mult_pos

section
variable {I : NSA.Obj.{3}} {Y : I → C.Obj}
  {B : ∀ i, D.Label (Y i)} {U : ∀ i, (Y i).Sub}

@[rich] theorem reward_raw (hy : Petit Y) (hb : Petit B) (hu : Richly U) :
    Reward (fun i => (B i).raw (U i)) := by unfold raw; rich [D.mult_pos.le]

@[rich] theorem reward_deg (hy : Petit Y) (hb : Petit B) (hu : Richly U) :
    Reward (fun i => (B i).deg (U i)) := by unfold deg; rich [D.mult_pos.le]

@[rich] theorem reward_excess (hy : Petit Y) (hb : Petit B) (hu : Richly U) :
    Reward (fun i => (B i).excess (U i)) := by unfold excess; rich

end

open Classical in
def slack :=
  if h : ∃ U, ∀ V, A.excess V ≤ A.excess U then A.excess h.choose else 0

theorem slack_eq {U} (u : ∀ V, A.excess V ≤ A.excess U) :
    A.slack = A.excess U := by
  let h : ∃ U, ∀ V, A.excess V ≤ A.excess U := ⟨_,u⟩
  rw [slack,dite_eq_left h]
  exact le_antisymm (u _) (h.choose_spec _)


@[legal] theorem legal_slack : Legal (fun {X} => @slack G _ C _ H t W D X) := by
  legal_intro I x lx a la
  obtain ⟨U,l,u⟩ := (stocked_sub x).max (fun i => (a i).excess) (by rich)
  rw [funext fun i => (a i).slack_eq (u i)]
  legal

theorem high : ∃ U, A.slack = A.excess U ∧ ∀ V, A.excess V ≤ A.excess U := by
  obtain ⟨U,_,u⟩ := (stocked_sub (fun _ : fixed Unit => X)).max (fun _ => A.excess) (by rich)
  exact ⟨_, A.slack_eq (u (std ())), u (std ())⟩
theorem slack_bound (U) : A.excess U ≤ A.slack :=
  let ⟨_,e,h⟩ := A.high
  (h U).trans_eq e.symm

def tent (x) := min A.slack (min (2*D.slope*x) (2*D.slope*(1-x)))

def rate (U : X.Sub) := A.tent (D.len U) - A.excess U

@[legal] theorem legal_rate : Legal (fun {X} => @rate G _ C _ H t W D X) := by
  unfold rate tent; legal

@[rich] theorem penalty_rate {I : NSA.Obj.{3}} {Y : I → C.Obj}
    {B : ∀ i, D.Label (Y i)} {U : ∀ i, (Y i).Sub}
    (hy : Petit Y) (hb : Petit B) (hu : Richly U) :
    Penalty (fun i => (B i).rate (U i)) := by
  unfold rate tent
  rich

theorem slack_nn : 0 ≤ A.slack := by simpa [excess,deg_bot] using A.slack_bound ⊥
@[simp] theorem rate_bot : A.rate ⊥ = 0 := by
  simp only [rate,excess,deg_bot,len_bot,tent]; cash only [A.slack_nn]

section
variable (size : D.len (⊤ : X.Sub) = 1)
include size
theorem excess_lip (U V) :
    |A.excess U - A.excess V| ≤ 2*D.slope * D.delta U V := by
  have t : |A.deg ⊤| ≤ D.slope := by
    have l : |A.deg ⊤ - A.deg ⊥| ≤ _ * D.delta ⊤ ⊥ := A.lip ⊤ ⊥
    simpa [A.deg_bot,size] using l
  have l : |A.deg U - A.deg V| ≤ _ * D.delta U V := A.lip U V
  cash only [t,l,D.len_delta U V] unfold [excess]

theorem rate_top : A.rate ⊤ = 0 := by
  simp only [rate,excess,size,tent]; cash only [A.slack_nn]

theorem rate_lip (U V) :
    |A.rate U - A.rate V| ≤ 4*D.slope * D.delta U V := by
  cash only [A.excess_lip size U V,D.len_delta U V] unfold [rate,tent]

theorem rate_nn (U) : 0 ≤ A.rate U := by
  have l := A.excess_lip size U ⊥
  have u := A.excess_lip size U ⊤
  have top : D.delta U ⊤ = 1 - D.len U := by
    rw [← size, len, len, delta,Sub.delta,Sub.leak,Sub.leak,top_inf_eq,inf_top_eq]
    cash
  rw [delta_bot,show A.excess ⊥ = 0 by simp [excess, deg_bot]] at l
  rw [top,show A.excess ⊤ = 0 by simp [excess,size]] at u
  cash only [l,u,A.slack_bound U] unfold [rate,tent]

def levy : Levy X where
  rate := A.rate
  nn := A.rate_nn size
  bot := A.rate_bot
  top := A.rate_top size
  legal_rate := by legal

end

/-- Lift a WC inequality through its full precision. -/
theorem scale_strong (D : Desk W) {x y : G.R} (h : x ≤ₐ[t.h.v] y) :
    D.mult * x ≤ₐ[G.res t.h.v] D.mult * y :=
  AlmostLE.mul_left_nonneg (by rtrop only [h]) D.mult_pos.le (by rtrop only)

theorem raw_super (U V : X.Sub) :
    A.raw U + A.raw V ≤ₐ[G.res t.h.v] A.raw (U ⊓ V) + A.raw (U ⊔ V) := by
  rw [raw,raw,raw,raw,← mul_add,← mul_add, Iso.image_inf,Hom.image_sup]
  exact scale_strong D (A.a.super _ _)

theorem deg_super (U V : X.Sub) :
    A.deg U + A.deg V ≤ₐ[G.res t.h.v] A.deg (U ⊓ V) + A.deg (U ⊔ V) := by
  rw [deg,deg,deg,deg,← mul_add,← mul_add, Iso.image_inf,Hom.image_sup]
  exact scale_strong D (A.a.super _ _ D.k)

/-- Concavity on a quadruple of lengths. -/
private theorem tent_quad {x y z w : G.R} (h : z+w=x+y)
    (l : z ≤ x) (r : z ≤ y) :
    A.tent z + A.tent w ≤ A.tent x + A.tent y := by
  cash unfold [tent]

theorem rate_submod (U V : X.Sub) :
    A.rate (U ⊓ V) + A.rate (U ⊔ V) ≤ₐ[G.res t.h.v] A.rate U + A.rate V := by
  have len : D.len (U ⊓ V) + D.len (U ⊔ V) = D.len U + D.len V :=
    D.book.len_inf_sup U V
  have tent := A.tent_quad len (D.book.len_mono inf_le_left) (D.book.len_mono inf_le_right)
  unfold rate excess
  trop +ring -triggers only [tent,A.deg_super U V, congrArg (A.deg ⊤ * ·) len]

theorem rate_move (i : X.Aut) (U) :
    A.rate (i.image U) ≤ₐ[G.res t.h.v]
      A.rate U + D.mult * A.a.pole A.a (A.dress A i.hom) := by
  have h := A.a.grade_reclip A.a (l := t.fast) D.k.le (A.dress A i.hom)
    (A.frame.image U) (A.frame.image ⊥)
  rw [dress_stop,dress_pass,Hom.stop_bot,Hom.pass_bot,
    i.ker_eq,inf_bot_eq] at h
  simp at h
  have k := scale_strong D
    (x := A.a.d _ D.k)
    (y := A.a.d _ D.k + A.a.pole A.a _) h
  simp only [rate,excess,D.len_iso,deg]
  trop +ring -triggers only [k]

namespace Home
variable {A} (h : A.Home)
include h

theorem excess_eq (U) : A.excess U =ₐ[D.r] A.deg U := by
  unfold excess
  trop only [h.balanced.vol,h.balanced.len_mod U]

theorem slack_tiny : A.slack =ₐ[D.r] 0 := by
  obtain ⟨V,s,_⟩ := A.high
  trop only [s,h.excess_eq V,h.balanced.bound V,A.slack_nn]

theorem tent_tiny (U : X.Sub) : A.tent (D.len U) =ₐ[D.r] 0 := by
  unfold tent
  trop only [h.slack_tiny,h.size,D.len_nn U,D.len_top U]

theorem rate_eq (U) : A.deg U =ₐ[D.r] -A.rate U := by
  unfold rate; trop only [h.excess_eq U,h.tent_tiny U]

theorem raw_le (U) : A.raw U ≤ₐ[D.r] -A.rate U :=
  (h.balanced.raw_le U).trans (h.rate_eq U).le

end Home
end Label
end OAI.NumberTheory.RankCircuits.MW.Desk
