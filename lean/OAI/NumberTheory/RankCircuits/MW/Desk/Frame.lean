/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.Iso
public import OAI.NumberTheory.RankCircuits.Square.WC.Reclip
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Book

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [C.Compact]
variable {t : Roof G} {W : Curve C H t} [W.Graded]
variable {X Y Z : C.Obj}

/-- Settings for billing a work curve. -/
structure Desk (W : Curve C H t) where
  r : G.R
  r_limit : t.r.Mod r
  unit : G.R
  unit_good : 0 < unit ∧ t.r.Mod unit ∧ t.r.Mod unit⁻¹
  /-- unit-price degree multiplier -/
  mult : G.R
  mult_good : 0 < mult ∧ t.r.Mod mult ∧ t.r.Mod mult⁻¹
  k : t.Speed
  high : 1 ≺ₐ[r] mult * k.rate * unit

namespace Desk
variable {D : Desk W}

/-- Framed bundle for the Desk. -/
structure Label (_D : Desk W) (X : C.Obj) where
  hot : HPrime → H.Obj
  a : W.Bundle X hot
  frame : X.Aut

namespace Label

def space (_D : Desk W) : Space.{2} :=
  ((internalSpace Dyn.{0}).hom ((internalSpace Dyn.{1}).prod
    (H.zoneSpace.prod H.zoneSpace))).prod (W.space.prod C.zoneSpace)

instance : Law (D.Label X) (space D) :=
  Law.pull (β := Σ h, W.Bundle X h × X.Aut) (fun x => ⟨x.hot,x.a,x.frame⟩)

instance : AllLegal (D.Label X) :=
  ⟨fun x I => ⟨x.a.legal_hot I, legal_all x.a I, legal_all x.frame I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G _ C _ H t W D) := by
  legal_intro I x hx h hh a ha f hf
  exact ⟨hh,ha,hf⟩

@[legal] theorem legal_hot : Legal (@hot G _ C _ H t W D) := by
  legal_intro I x hx a ha; exact ha.1

@[legal] theorem legal_a : Legal (@a G _ C _ H t W D) := by
  legal_intro I x hx a ha; exact ha.2.1

@[legal] theorem legal_frame : Legal (@frame G _ C _ H t W D) := by
  legal_intro I x hx a ha; exact ha.2.2

variable (A : D.Label X) (B : D.Label Y)

def product : D.Label (X ×ₕ Y) :=
  ⟨_, A.a ×ᵥ B.a, ⟨A.frame.hom.prod B.frame.hom, by
    constructor
    · intro s x y h
      simpa [El.ext_iff] using h
    · intro s x
      exact ⟨(A.frame.symm x.fst).pair (B.frame.symm x.snd),by simp⟩⟩⟩

@[legal] theorem legal_product : Legal (fun {X Y} => @product G _ C _ H t W X Y D) := by unfold product; legal

@[simp] theorem product_a : (A.product B).a = (A.a ×ᵥ B.a) := rfl

@[simp] theorem product_frame_apply {s} (x : (X ×ₕ Y).El s) :
    (A.product B).frame x = (A.frame x.fst).pair (B.frame x.snd) :=
  Hom.prod_apply ..

@[simp] theorem product_image (U : X.Sub) (V : Y.Sub) :
    (A.product B).frame.image (U.prod V) =
      (A.frame.image U).prod (B.frame.image V) := by
  rw [← (A.product B).frame.image_preimage ((A.frame.image U).prod _)]
  congr 1
  ext; simp

/-- In frames. -/
def dress (f : X ⟶ₕ Y) :=
  B.frame.hom.comp (f.comp A.frame.symm.hom)

@[simp] theorem dress_apply (f : X ⟶ₕ Y) {s} (x : X.El s) :
    (A.dress B f) x = B.frame (f (A.frame.symm x)) := by simp [dress]

theorem dress_eq (f g : X ⟶ₕ Y)
    (h : ∀ ⦃s⦄ (x : X.El s), B.frame (f x) = g (A.frame x)) :
    A.dress B f = g := by ext; simp [h]

theorem dress_image (f : X ⟶ₕ Y) (U : X.Sub) :
    (A.dress B f).image (A.frame.image U) = B.frame.image (f.image U) := by
  simp [dress,Hom.image_comp]

theorem dress_pass (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    (A.dress B f).pass (A.frame.image U) (B.frame.image V) = B.frame.image (f.pass U V) := by
  simp [Hom.pass,dress_image,Hom.image_sup]

theorem dress_stop (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    (A.dress B f).stop (A.frame.image U) (B.frame.image V) = A.frame.image (f.stop U V) := by
  simp [dress,Hom.stop,Iso.image_inf,Hom.preimage_comp,Iso.preimage_eq]

/-- Normalized raw degree. -/
def raw (U : X.Sub) : G.R :=
  D.mult * A.a.d (A.frame.image U)

@[legal] theorem legal_raw : Legal (fun {X} => @raw G _ C _ H t W X D) := by
  unfold raw; legal

def Flow (f : X ⟶ₕ Y) : Prop :=
  D.mult * A.a.pole B.a (A.dress B f) ≤ₐ[D.r] 0

end Label

variable (D)

def slope : G.R := D.mult * D.k.rate * D.unit

theorem slope_nn : 0 ≤ D.slope := by cash [D.mult_good,D.unit_good] unfold [slope]
theorem slope_high : 1 ≺ₐ[D.r] D.slope := D.high
theorem unit_pos : 0 < D.unit := D.unit_good.1
theorem mult_pos : 0 < D.mult := D.mult_good.1

namespace Bounds

attribute [scoped trop_trigger slope] slope_nn slope_high
attribute [scoped trop_trigger r] Desk.r_limit
attribute [scoped trop_trigger mult] mult_good mult_pos
attribute [scoped trop_trigger unit] unit_good unit_pos
attribute [scoped cash_rule rhs] slope_nn unit_pos mult_pos

end Bounds
open scoped Bounds

theorem scale_le {x y : G.R} (h : x ≤ₐ[t.h.v] y) :
    D.mult * x ≤ₐ[D.r] D.mult * y := by
  rtrop +ring only [h,D.mult*(x-y)]

theorem scale_eq {x y : G.R} (h : x =ₐ[t.h.v] y) :
    D.mult * x =ₐ[D.r] D.mult * y :=
  (D.scale_le h.le).antisymm (D.scale_le h.symm.le)

theorem scale_split {x y z : G.R} (h : x ≤ₐ[t.h.v] y + z) :
    D.mult * x ≤ₐ[D.r] D.mult * y + D.mult * z := by
  rw [← mul_add]; exact D.scale_le h

theorem scale_strip {x y z : G.R} (hz : D.mult * z ≤ₐ[D.r] 0) (h : x ≤ₐ[t.h.v] y + z) :
    D.mult * x ≤ₐ[D.r] D.mult * y := by
  trop -triggers only [hz,D.scale_split h]

variable {D}
namespace Label

variable {A : D.Label X} {B : D.Label Y} {R : D.Label Z}

theorem Flow.comp {f g} (g₀ : B.Flow R g) (f₀ : A.Flow B f) :
    A.Flow R (g.comp f) := by
  have e : A.dress R (g.comp f) = (B.dress R g).comp (A.dress B f) := by ext; simp
  unfold Flow at *
  rw [e]
  have k := D.scale_split (A.a.pole_comp B.a R.a (A.dress B f) (B.dress R g))
  exact k.trans (by simpa using f₀.add g₀)

theorem Flow.add {f g} (f₀ : A.Flow B f) (g₀ : A.Flow B g) : A.Flow B (f+g) := by
  have e : A.dress B (f+g) = A.dress B f + A.dress B g := by ext; simp
  unfold Flow at *
  rw [e]
  have k := D.scale_split (A.a.pole_add B.a (A.dress B f) (A.dress B g))
  exact k.trans (by simpa using f₀.add g₀)

theorem Flow.neg {f} (f₀ : A.Flow B f) : A.Flow B (-f) := by
  have e : A.dress B (-f) = -A.dress B f := by ext; simp
  unfold Flow
  rw [e]
  exact (D.scale_le (A.a.pole_neg B.a _).le).trans f₀

theorem structural (f : X ⟶ₕ Y) {g : X ⟶ₕ Y} {i} (h : A.a.Arrow B.a g i)
    (e : ∀ ⦃s⦄ (x : X.El s), B.frame (f x) = g (A.frame x)) :
    A.Flow B f := by
  rw [Flow, dress_eq A B f g e]
  simpa only [mul_zero] using D.scale_le (y:=0) h.pole.le

variable (A)
def deg (U : X.Sub) : G.R :=
  D.mult * A.a.d (A.frame.image U) D.k

@[legal] theorem legal_deg : Legal (fun {X} => @deg G _ C _ H t W X D) := by unfold deg; legal

theorem deg_bot : A.deg ⊥ = 0 := by simp [deg]

theorem lip (U V) :
    |A.deg U - A.deg V| ≤ D.slope * (U.delta V / D.unit) := by
  have h := A.a.d_lip (A.frame.image U) (A.frame.image V) D.k
  simp only [Sub.delta,Iso.leak_image] at h
  rw [deg, deg, ← mul_sub, abs_mul, abs_of_pos D.mult_pos]
  apply le_trans (mul_le_mul_of_nonneg_left h D.mult_pos.le)
  cash only unfold [deg,slope,Sub.delta]

theorem deg_prod (B : D.Label Y) (U V) :
    (A.product B).deg (U.prod V) =ₐ[D.r] A.deg U + B.deg V := by
  rw [deg, deg, deg, product_image, ← mul_add]
  exact D.scale_eq (A.a.d_prod B.a _ _ D.k)

variable {A}

theorem grade {f} (h : A.Flow B f) (U V) :
    A.deg U + B.deg V ≤ₐ[D.r] A.deg (f.stop U V) + B.deg (f.pass U V) := by
  have le := A.a.grade_reclip B.a (l := t.fast) D.k.le (A.dress B f)
    (A.frame.image U) (B.frame.image V)
  rw [dress_stop, dress_pass] at le
  unfold deg
  rw [← mul_add, ← mul_add]
  exact D.scale_strip h le

end Label

/-- Tickets on the work curve. -/
def book (D : Desk W) : Book C where
  unit := D.unit
  unit_pos := D.unit_pos
  r := D.r
  slope := D.slope
  Label := D.Label
  space := Label.space D
  d' := Label.deg
  prod' := Label.product
  arrow := Label.Flow
  legal_d := Label.legal_deg
  legal_prod := Label.legal_product
  d_bot' := Label.deg_bot
  slope_mono A U V h := by
    have k := A.lip U V
    have e : U.delta V = V.dim - U.dim := by
      simp [Sub.delta, Sub.leak, inf_comm V, inf_eq_left.mpr h]
    rw [e] at k
    cash only [k]
  prod_add := Label.deg_prod
  grade := Label.grade
  id A := Label.structural _ (A.a.arrow_id) (by simp)
  comp := Label.Flow.comp
  zero A B := Label.structural _ (A.a.arrow_zero B.a) (by simp)
  neg := Label.Flow.neg
  add := Label.Flow.add
  inl A B := Label.structural _ (A.a.arrow_inl B.a) (by simp)
  inr A B := Label.structural _ (A.a.arrow_inr B.a) (by simp)
  fst A B := Label.structural _ (A.a.arrow_fst B.a) (by simp)
  snd A B := Label.structural _ (A.a.arrow_snd B.a) (by simp)

end Desk
end OAI.NumberTheory.RankCircuits.MW
