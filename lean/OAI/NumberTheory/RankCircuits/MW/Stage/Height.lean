/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Stage.Tint
public import OAI.NumberTheory.RankCircuits.MW.VerPrice
public import OAI.NumberTheory.RankCircuits.MW.Desk.Repair
public import OAI.NumberTheory.RankCircuits.MW.Kite.Split

public import OAI.NumberTheory.RankCircuits.Rich.Lift

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Stage
open Tariff
open scoped Bounds

variable {z : Station} (S : Stage z)
variable [PlaceAPI]
variable [SQ.Passage]


open Desk

/-- Normalized height on the corrected bundle. -/
def invoice (F : S.V.Flag) :=
  -(S.D.mult * F.lift (fun U => (S.k.body S.s 0).d U))

@[legal] theorem legal_invoice : Legal S.invoice := by unfold invoice; legal

theorem invoice_eq (F) : S.invoice F = S.base.cost F := by
  unfold invoice Label.cost
  layer x
  rw [S.raw, S.raw]
  ring

/-- Public clipped height functional (recovered through fine precision). -/
def levy : Levy S.V := S.base.levy S.len

abbrev height := S.levy.cost

@[legal] theorem legal_height : Legal S.height := S.levy.legal_cost

@[rich] theorem penalty_height {I : NSA.Obj.{3}} {F : I → S.V.Flag} (hF : Richly F) :
    Penalty (fun i => S.height (F i)) := by
  change Penalty (fun i => (F i).lift S.base.rate)
  rich

theorem height_nn (F) : 0 ≤ S.height F := S.levy.nonneg F

theorem home : S.base.Home := ⟨S.len,S.balanced⟩

theorem rate (U) : S.base.deg U =ₐ[S.D.r] -S.levy.rate U :=
  S.home.rate_eq U

theorem height_le {F : S.V.Flag} {c} (w : F.box c) (m : S.r.Mod c) :
    S.height F ≤ₐ[S.D.r] S.invoice F := by
  rw [invoice_eq]
  exact S.home.cost w (by rtrop only [m])


theorem recover {F : S.V.Flag} {c} (w : F.box c) (p : 0 ≤ c) (m : S.r.Mod c) :
    ∃ Y : S.V.Flag, Y.box c ∧
      S.invoice Y + S.D.slope * (F.d₁ Y / S.V.dim) ≤ₐ[S.D.r] S.height F := by
  simp only [S.invoice_eq]
  exact S.home.repair p (by rtrop only [m]) w

theorem recover_near {F : S.V.Flag} {c} (w : F.box c) (p : 0 ≤ c) (m : S.r.Mod c)
    (cheap : S.height F ≼ₐ[S.D.r] 1)
    {v : z.G.R} (r : S.D.r ≼ₐ[v] 1) (below : 1 ≺ₐ[v] S.D.slope) :
    ∃ Y : S.V.Flag, Y.box c ∧
      S.invoice Y ≤ₐ[S.D.r] S.height F ∧ F.d₁ Y / S.V.dim ≺ₐ[v] 1 := by
  obtain ⟨Y,y,b⟩ := S.recover w p m
  refine ⟨Y,y,?_⟩
  trop -triggers only [S.height_nn Y,S.height_le y m,b,cheap,r,below,
    S.dim_pos,S.D.slope_nn,F.d₁_nonneg Y]

theorem scalar_loss {U} (cheap : S.base.deg U ≼ₐ[S.D.r] 1)
    {a} (p : S.k.f.Mod (z.price (z.scalar a))) :
    (Levy.loss (S.sv a)).rate U ≤ₐ[S.D.r] 0 := by
  obtain ⟨V,v⟩ := S.base.recovery U
  obtain ⟨_,near,c⟩ := S.balanced.recovery cheap v
  have leak : S.k.f.Tiny ((S.sv a).image V |>.leak V).val :=
    ((S.stable (U:=V) (by rtrop only [c])).scalar _ p).tiny
  have ineq :
      (Levy.loss (S.sv a)).rate U ≤ ((S.sv a).image V).leak V / S.D.unit + S.D.delta U V := by
    change ((S.sv a).image U).leak U / S.V.dim ≤ _
    rw [S.dim,delta,←add_div]
    refine div_le_div_of_nonneg_right ?_ S.D.unit_pos.le
    cash only [((S.sv a).image U).leak_triangle ((S.sv a).image V) U,
      ((S.sv a).image V).leak_triangle V U,(S.sv a).leak_image_le U V] unfold [Sub.delta]
  rtrop only [ineq,leak,near]

theorem scalar_fee {F : S.V.Flag} {c} (w : F.box c) (p : 0 ≤ c) (m : S.r.Mod c)
    (cheap : S.height F ≼ₐ[S.D.r] 1)
    {a} (price : S.k.f.Mod (z.price (z.scalar a))) :
    (Levy.loss (S.sv a)).cost F ≤ₐ[S.D.r] 0 := by
  let l := Levy.loss (S.sv a)
  refine S.levy.test_le w p (by rtrop only [m]) cheap _ l.bot l.top ?_ l.legal_rate
  intro U
  refine ⟨?_,fun h => S.scalar_loss (by trop -triggers only [S.rate U, h]) price⟩
  have : l.rate U ≤ 1 := by
    change ((S.sv a).image U).leak U / S.V.dim ≤ 1
    refine (div_le_one S.dim_pos).mpr ((Sub.leak_le_dim _ _).trans ?_)
    simpa using Sub.dim_mono (le_top (a:= (S.sv a).image U))
  change max (l.rate U) 0 ≼ₐ[S.D.r] 1
  trop -triggers only [this]

/-- Price condition, normalized pole tiny through `g`. -/
def Free (g : Scale) (i : S.V.Aut) :=
  g ≤ z.h ∧ g.Tiny (S.D.mult * (S.k.body S.s 0).pole (S.k.body S.s 0) i).val

theorem free_of_flow {i : S.V.Aut} (h : S.base.Flow S.base i) : S.Free S.r i := by
  refine ⟨by trop,?_⟩
  rw [Label.Flow,Label.dress_eq S.base S.base i.hom i.hom (by simp [base,arc])] at h
  change S.D.mult * (S.k.body S.s 0).pole (S.k.body S.s 0) i ≤ₐ[S.D.r] 0 at h
  rtrop only [h,(S.k.body S.s 0).pole_nonneg (S.k.body S.s 0) i,S.D.mult_pos]

theorem free_ver {A} {i : S.V.Aut} (e : i.hom = z.ver S.s A)
    {g} (lo : S.k.f ≤ g) (hi : g ≤ z.u) (price : g.Tiny (z.price A)) :
    S.Free g i := by
  have p : z.u.Mod (z.price A) := by trop -triggers
  have b := ver_price S.k S.ok (x:=0) (by trop) S.k.ready_coat p
  rw [←e] at b
  have t : g.Tiny (z.price A * S.s.nu) := by trop only [lo,price]
  have c : ((S.k.body S.s 0).pole (S.k.body S.s 0) i).val ≤ₐ[z.u.v] z.price A * S.s.nu := b.pole
  refine ⟨by trop only [hi],?_⟩
  rtrop only [t,c,lo,hi,(S.k.body S.s 0).pole_nonneg (S.k.body S.s 0) i]

variable {S} {g : Scale} {i : S.V.Aut}

/-- Clipped rate monotonicity through finer precision. -/
theorem Free.rate (h : S.Free g i) (U) :
    (S.levy.rate (i.image U)).val ≤ₐ[g.v] (S.levy.rate U).val := by
  have p := S.base.rate_move i U
  rw [Label.dress_eq S.base S.base i.hom i.hom (by simp [base,arc])] at p
  change S.levy.rate (i.image U) ≤ₐ[z.G.res z.h.v]
      S.levy.rate U + S.D.mult * (S.k.body S.s 0).pole (S.k.body S.s 0) i at p
  rtrop only [p,h.1,h.2]

theorem Free.height {F : S.V.Flag} (h : S.Free g i) {c} (w : F.box c) (p : 0 ≤ c)
    (m : g.Mod c) :
    S.height (i.move F) ≤ₐ[z.G.res g.v] S.height F := by
  unfold Stage.height Levy.cost
  rw [i.lift_move F _ S.levy.legal_rate]
  have : c ≼ₐ[(z.G.res g.v).val] 1 := by rtrop only [h.1,m]
  layer x
  rw [HX.Obj.Flag.cut_zero]
  rcases le_or_gt x (-c) with lo|lo
  · left; rw [ite_eq_left (by cash),w.low lo]; simp
  rcases le_or_gt x c with hi|hi
  · right
    refine ⟨?_,by trop -triggers only [lo,hi,this]⟩
    have le : S.levy.rate (i.image (F.cut x)) ≤ₐ[z.G.res g.v] S.levy.rate (F.cut x) := by
      rtrop only [h.rate (F.cut x),h.1]
    split <;> simpa using le
  · left; rw [ite_eq_right (by cash),w.high hi]; simp

end Stage
end OAI.NumberTheory.RankCircuits.MW
