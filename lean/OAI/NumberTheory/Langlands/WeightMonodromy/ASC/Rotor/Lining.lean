module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Sew
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Stitch
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Bell
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Distinct.BraceTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Signal latch action. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Lab EN

variable {G I : Type} [Finite I] (d : Recipe G I) {Γ : Geo finiteKit}

private def latchRest : (d.stock.Rest.prod d.stock.Rest).Gate (d.stock.Rest.prod d.stock.Rest) where
  toEquiv := {
    toFun t := (t.1, t.2.1 + d.b t.1.2, t.2.2)
    invFun t := (t.1, t.2.1 - d.b t.1.2, t.2.2)
    left_inv := by intro; simp
    right_inv := by intro; simp
  }
  isMap' := trivial

private theorem pair_latch {A B : Alphabet}
    (lock : Gate ((A.prod B).prod (A.prod B)) ((A.prod B).prod (A.prod B)))
    (s : Gate (A.prod A) (A.prod A)) (t : Gate (B.prod B) (B.prod B))
    (eqn : lock.trans (.shuffle A B A B) = (Gate.shuffle A B A B).trans (s.prod t))
    (q : State Γ A) (h : push s (q ⊗ₑ q) = q ⊗ₑ q) :
    push lock ((q ⊗ₑ 0) ⊗ₑ (q ⊗ₑ 0)) = (q ⊗ₑ 0) ⊗ₑ (q ⊗ₑ 0) := by
  apply push_injective (Gate.shuffle A B A B)
  rw [← push_trans, eqn, push_trans, push_shuffle, push_prod, h, zero_tens_zero, push_zero]

variable {R : Arith} [LMS.CompletionTheory.{0}] {v : R.Place}
  {r : Regs finiteKit.groupoid R}

/-- A displayed signal emitting to itself gives the local latch. -/
theorem Poster.latch (P : Poster v.system r Γ)
    (q : State Γ d.Hot) (h : Emits (hub d) q q)
    (z : Pin v r d.stock) (eqn : z.hot = P.showAt q) :
    v.system.act (r.iso d.latch) z.double = z.double := by
  let A := d.Hot
  let B := d.stock.Rest
  let g : Gate ((A.prod B).prod (A.prod B)) ((A.prod B).prod (A.prod B)) := d.latch
  have latch := congrArg P.showAt
    (pair_latch g (shear (hub d) (.id _)) (latchRest d) (by ext; rfl) q h)

  rw [P.gate, P.pair, P.pair, P.zero] at latch
  unfold Pin.double Pin.core
  rw [eqn]
  exact latch

theorem Pin.core_route (z : Pin v r d.stock) :
    z.core = route r (.left _ _) z.hot :=
  (route_left ..).symm

theorem Pin.full_route (z : Pin v r d.stock) :
    z.full = route r d.hot z.hot := by
  let f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port d.Hot d.stock.core := .left _ _
  let g : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port d.stock.core d.stock.full := .left _ _
  exact (route_left r d.stock.Fresh z.core).symm.trans
    ((congrArg (route r g) (z.core_route d)).trans (route_trans r f g _).symm)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Fresh-place patch payment. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
namespace Drum

variable {R : Arith} [LMS.CompletionTheory.{0}] [Ambient R]
  {K : GField} {S : Static} {M : Mount S R} {H : Alphabet}
  (d : Drum R K) (h : M.Valid) (C : Climate S)

/-- Fresh fee is bounded below by generic pairing with the fresh thermal
tag. -/
def KeepsCold (t : ℝ) (J : d.Fee M H) : Prop :=
  ∀ {A} (f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port H A) (u : (d.shell M A).Cut),
    (Score.ind u).pair ((Sb.pair d.bundle.gen (M.r.tile A).gen).rightHom.mapScore
      (send h (C.tag f t)).toScore) ≤ J f u

variable [FormComplete R]
  {p : Bool → R.Place} {l : ∀ i, Halo (p i)} {q : ∀ i, (p i).system (M.r.row H)}

theorem line (hc : C.Valid)
    (hp : Distinct p) (hl : ∀ i, (l i).Stitches)
    {τ θ : ℝ} (ht : 0 ≤ τ)
    (cold : d.KeepsCold h C (-(τ*θ)) (d.bell (l true) (q true)))
    {A : Alphabet} (f : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port H A) (F : Form (M.r.tile A).gen)
    (install : F = brace p (M.r.row A) (fun i => route M.r f (q i)))
    {x} (hx : d.Fits x) :
    -((d.bundle.form.tensor F).d (d.link h x)) ≤
      d.raw h x + ((draft d.I.len x ((C.tag f (-θ)).scale τ) -
        d.bell (l false) (q false) f (d.link h x) : ℝ) : EReal) := by

  rw [hc.scale_tag f _ ht, mul_neg]
  let u := d.link h x
  let Y := cabin M.r d.row A
  let z : ∀ i, (p i).system Y := fun i => echo M.r d.row (route M.r f (q i))
  have eq : d.bundle.form.tensor F = brace p Y z := by
    have base : brace p d.row 0 = d.bundle.form := hp.brace_zero d.row
    rw [install, ← base]
    exact (hp.brace_mul _ _).symm
  have degree := hp.stitch hl Y z u
  let e (i : Bool) := d.bell (l i) (q i) f u
  rw [Fintype.sum_bool] at degree
  change (brace p Y z).d u = _ + ((e true + e false : ℝ) : EReal) at degree
  rw [eq, degree, EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)),
    sub_eq_add_neg, ← EReal.coe_neg]
  apply add_le_add le_rfl
  apply EReal.coe_le_coe_iff.mpr
  rw [neg_add, ← sub_eq_add_neg]
  exact sub_le_sub ((neg_le_neg (cold f u)).trans (link_draft h hx _)) le_rfl

theorem adjust (hc : C.Valid)
    (hp : Distinct p) (hl : ∀ i, (l i).Stitches)
    {τ : ℝ} (ht : 0 ≤ τ)
    {I : Type} [Finite I] (r : Recipe K.G I)
    (z : ∀ i, Pin (p i) M.r r.stock)
    (cold : d.KeepsCold h C (-(τ*r.theta)) (d.bell (l true) (z true).hot)) :
    d.Adjust h r C (d.bell (l false) (z false).hot) (sew z) τ where
  core_le hx := by
    rw [← Bundle.d_form, ← Bundle.tensor_form]
    exact d.line h C hc hp hl ht (q := fun i => (z i).hot) cold (core r) _
      ((hp.sew_core z).trans (congrArg _ (funext fun i => (z i).core_route r))) hx
  full_le hx := by
    rw [← Bundle.d_form, ← Bundle.tensor_form]
    exact d.line h C hc hp hl ht (q := fun i => (z i).hot) cold r.hot _
      ((hp.sew_full z).trans (congrArg _ (funext fun i => (z i).full_route r))) hx

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
