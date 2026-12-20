/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Desk.Frame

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

namespace Desk
open scoped Bounds
variable {D : Desk W}

/-! Normalizations (agreeing with the book). -/
section
variable (D : Desk W)

def len (U : X.Sub) := U.dim / D.unit
def delta (U V : X.Sub) := U.delta V / D.unit

@[legal] theorem legal_len : Legal (fun {X} => @len G _ C _ H t W X D) := by unfold len; legal
@[legal] theorem legal_delta : Legal (fun {X} => @delta G _ C _ H t W X D) := by unfold delta; legal

theorem len_nn (U : X.Sub) : 0 ≤ D.len U := D.book.len_nn U
theorem len_top (U : X.Sub) : D.len U ≤ D.len (⊤ : X.Sub) := D.book.len_mono le_top

@[simp] theorem len_bot : D.len (⊥ : X.Sub) = 0 := by simp [len]
@[simp] theorem len_prod (U : X.Sub) (V : Y.Sub) : D.len (U.prod V) = D.len U + D.len V := D.book.len_prod ..
@[simp] theorem len_iso (U : X.Sub) (i : X ≃ₕ Y) : D.len (i.image U) = D.len U := by simp [len]

open scoped HX.Sizes

theorem delta_nn (U V : X.Sub) : 0 ≤ D.delta U V := by cash unfold [delta]


@[simp] theorem delta_self (U : X.Sub) : D.delta U U = 0 := by simp [delta]
@[simp] theorem delta_bot (U : X.Sub) : D.delta U ⊥ = D.len U := by simp [delta,len]
theorem delta_comm (U V : X.Sub) : D.delta U V = D.delta V U := by rw [delta,Sub.delta_comm,delta]

theorem triangle (U V A : X.Sub) : D.delta U A ≤ D.delta U V + D.delta V A := by
  cash only [U.delta_triangle V A] unfold [delta]

theorem len_delta (U V : X.Sub) : |D.len U - D.len V| ≤ D.delta U V := by
  have h := D.triangle U V ⊥
  have g := D.triangle V U ⊥
  simp only [delta_bot, D.delta_comm V U] at h g
  cash only [h,g]

theorem len_tilt {c} (hc : c ≼ₐ[D.r] 1) (U V : X.Sub) :
    c * D.len V - D.slope * D.delta U V ≤ c * D.len U := by
  have : |c| ≤ D.slope := by trop only [hc]
  cash only [this,D.len_delta U V]

end

namespace Label

variable (A : D.Label X)

def bump := D.mult * A.a.bump D.k

theorem bump_nn : 0 ≤ A.bump :=
  mul_nonneg D.mult_pos.le (A.a.bump_nonneg D.k.le)


def Reaches (U V : X.Sub) : Prop :=
  A.deg U + A.bump = A.raw V - D.slope * D.delta U V

theorem delta_mul (U V : X.Sub) :
    D.slope * D.delta U V =
    D.mult * (D.k.rate * (A.frame.image U).delta (A.frame.image V)) := by
  rw [A.frame.injective.delta_image]
  cash unfold [delta, slope]

theorem reclip (U V : X.Sub) :
    A.raw V - D.slope * D.delta U V ≤ A.deg U + A.bump := by
  rw [A.delta_mul]
  cash only [A.a.le_reclip (l:=t.fast) D.k.le (A.frame.image U) (A.frame.image V)] unfold [raw,deg,bump]

theorem recovery (U) : ∃ V, A.Reaches U V := by
  obtain ⟨V,h⟩ := A.a.best (A.frame.image U) D.k
  refine ⟨A.frame.symm.image V,?_⟩
  unfold Reaches raw
  rw [A.delta_mul,A.frame.image_symm_image]
  cash only [h.reclip (l:=t.fast) D.k.le] unfold [deg,bump]

theorem raw_top : A.raw ⊤ = D.mult * A.a.vol := by simp [raw]
theorem raw_bot : A.raw ⊥ = 0 := by simp [raw]


theorem raw_prod (B : D.Label Y) (U V) :
    (A.product B).raw (U.prod V) =ₐ[D.r] A.raw U + B.raw V := by
  rw [raw, raw, raw, product_image, ← mul_add]
  exact D.scale_eq (A.a.d_prod B.a _ _)

theorem Flow.raw_grade {A : D.Label X} {B : D.Label Y} {f} (h : A.Flow B f) (U V) :
    A.raw U + B.raw V ≤ₐ[D.r] A.raw (f.stop U V) + B.raw (f.pass U V) := by
  have le := A.a.grade B.a (A.dress B f) (A.frame.image U) (B.frame.image V)
  rw [dress_stop,dress_pass] at le
  unfold raw
  rw [← mul_add,← mul_add]
  exact D.scale_strip h le

theorem Flow.raw_image {A : D.Label X} {B : D.Label Y} {f} (h : A.Flow B f) (U) :
    A.raw U ≤ₐ[D.r] A.raw (U ⊓ f.ker) + B.raw (f.image U) := by
  simpa [raw_bot] using h.raw_grade U ⊥

/-- Split the raw cost with exact length split. -/
theorem raw_split (B : D.Label Y) (T : (X ×ₕ Y).Sub) :
    ∃ U V, D.len T = D.len U + D.len V ∧
      (A.product B).raw T ≤ₐ[D.r] A.raw U + B.raw V := by
  let f := Hom.fst X Y
  let g := Hom.snd X Y
  refine ⟨f.image T,g.image (T ⊓ f.ker),?_⟩
  have joint : T ⊓ f.ker ⊓ g.ker = ⊥ := by
    rw [inf_assoc,show f.ker ⊓ g.ker = ⊥ by ext; simp [f,g,El.ext_iff],inf_bot_eq]

  constructor
  · have h := g.dim_inf_ker_add_image (T ⊓ f.ker)
    rw [joint,Sub.dim_bot] at h
    cash only [h,f.dim_inf_ker_add_image T] unfold [len]
  · have hi : (A.product B).Flow A f := D.book.fst A B
    have hj : (A.product B).Flow B g := D.book.snd A B
    have e := hj.raw_image (T ⊓ f.ker)
    rw [joint,raw_bot] at e
    trop -triggers only [e,hi.raw_image T]


/-- Raw semistability. -/
structure Balanced (c : G.R) : Prop where
  len : D.len (⊤ : X.Sub) ≼ₐ[D.r] 1
  price : c ≼ₐ[D.r] 1
  upper (U) : A.raw U ≤ₐ[D.r] c * D.len U
  top : A.raw ⊤ =ₐ[D.r] c * D.len (⊤ : X.Sub)

namespace Balanced

variable {A} {c : G.R}

theorem product {B : D.Label Y} (a : A.Balanced c) (b : B.Balanced c) :
    (A.product B).Balanced c := by
  have t : (⊤ : X.Sub).prod (⊤ : Y.Sub) = ⊤ := by ext; simp
  refine ⟨?_,a.price,?_,?_⟩
  · rw [← t,len_prod]; trop only [a.len,b.len]
  · intro T
    obtain ⟨U,V,l,r⟩ := A.raw_split B T
    rw [l,mul_add]
    exact r.trans ((a.upper U).add (b.upper V))
  · rw [← t,len_prod,mul_add]
    exact (A.raw_prod B ⊤ ⊤).trans (a.top.add b.top)

theorem len_mod (a : A.Balanced c) (U : X.Sub) :
    D.len U ≼ₐ[D.r] 1 := by trop only [a.len,D.len_nn U,D.len_top U]

theorem upper_bump (a : A.Balanced c) (U) :
    A.deg U + A.bump ≤ₐ[D.r] c * D.len U := by
  obtain ⟨V,e⟩ := A.recovery U
  rw [e]
  trop only [a.upper V,D.len_tilt a.price U V]


theorem bump (a : A.Balanced c) : A.bump =ₐ[D.r] 0 := by
  have h := a.upper_bump ⊥
  rw [len_bot,deg_bot] at h
  trop only [h,A.bump_nn]

theorem bound (a : A.Balanced c) (U) : A.deg U ≤ₐ[D.r] c * D.len U := by
  trop only [a.upper_bump U,a.bump]

theorem raw_le (a : A.Balanced c) (U) : A.raw U ≤ₐ[D.r] A.deg U := by
  have h := A.reclip U U
  rw [delta_self] at h
  trop only [h,a.bump]

theorem vol (a : A.Balanced c) : A.deg ⊤ =ₐ[D.r] c * D.len (⊤ : X.Sub) := by
  trop only [a.bound ⊤, a.raw_le ⊤, a.top]

theorem recovery {U V} (a : A.Balanced c) (u : A.deg U ≼ₐ[D.r] 1) (h : A.Reaches U V) :
    D.slope * D.delta U V ≼ₐ[D.r] 1 ∧ D.delta U V ≺ₐ[D.r] 1 ∧
      A.raw V ≼ₐ[D.r] 1 := by
  unfold Reaches at h
  trop only [u,h,a.bump,a.price,a.upper V,a.len_mod V,D.delta_nn U V]

end Balanced

end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
