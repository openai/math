module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Token
public import OAI.NumberTheory.Langlands.TrailOps
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Gap

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# A vent sending unary trails to tokens
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

@[expose] public section
open ArithmeticIntersections Arith FundamentalCurve Tower.Level TopologicalSpace
open scoped Ac CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
variable {J : Type}
variable {X Y : L.Spool}

def spoolProd (x : X.End) (y : Y.End) := X.wr Y x * X.wl Y y

lemma spoolProd_hom (x : X.End) (y : Y.End) :
    KEnd.hom (spoolProd x y) = KEnd.hom x ⊗ₐ KEnd.hom y := KEnd.hom_left_mul_right ..

/-- Send a trail on a unary wire to the leg grid. -/
structure Vent (L : T.Level) (J : Type) where
  blow (X : L.Spool) : X.End →* Op J X
  wr {X : L.Spool} (Y : L.Spool) (x : X.End) :
    blow _ (X.wr Y x) = onOp (X.wr Y) (blow X x)
  wl {Y : L.Spool} (X : L.Spool) (y : Y.End) :
    blow _ (X.wl Y y) = onOp (X.wl Y) (blow Y y)

lemma _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail.later [Spot B.R] [L.WindowDepth]
    {p} {X Y : L.Spool} {f : X.End →ₐ[B.k] Y.End}
    (hf : Later f) {x : X.End} (hx : L.Trail X.h X.h p (KEnd.hom x)) :
    L.Trail Y.h Y.h p (KEnd.hom (f x)) := by
  induction hf with
  | id => exact hx
  | @wr Y Z f _ _ ih =>
    have h := ih.tensor (trail_of_strict Z.h.strict_aid)
    rw [add_zero] at h
    exact h
  | @wl Y Z f _ _ ih =>
    have h := (trail_of_strict Z.h.strict_aid).tensor ih
    rw [zero_add] at h
    exact h

namespace Vent

variable (v : Vent L J)

def still (L : T.Level) (J : Type) : Vent L J where
  blow _ := { toFun := fun x _ => x, map_one' := rfl, map_mul' := fun _ _ => rfl }
  wr _ _ := rfl
  wl _ _ := rfl

lemma prod (x : X.End) (y : Y.End) :
    v.blow _ (spoolProd x y) = tensorOp (v.blow X x) (v.blow Y y) := by
  rw [spoolProd,map_mul,v.wr,v.wl]; rfl

variable {R P : Type} [Ring R] [Algebra B.k R]

def Fits (m : Market L J R P) (b : P) (p : L.CompactPt → ℝ) : Prop :=
  ∃ (X : L.Spool) (u : (Op J X)ˣ), m.Token u b ∧
    ∃ x, u.val = v.blow X x ∧ L.Trail X.h X.h p (KEnd.hom x)

variable {v} {m : Market L J R P}
variable [Spot B.R]

lemma Fits.add [AddCommMonoid P] [LE P] (hm : m.Valid)
    {a b : P} {p q} (hp : v.Fits m a p) (hq : v.Fits m b q) :
    v.Fits m (a+b) (p+q) := by
  obtain ⟨X,u,hu,x,e,hx⟩ := hp
  obtain ⟨Y,w,hw,y,f,hy⟩ := hq
  refine ⟨_,tensorUnit u w,hu.tensor hm hw,spoolProd x y,?_,?_⟩
  · rw [tensorUnit_val,e,f,prod]
  · rw [spoolProd_hom]; exact hx.tensor hy

local notation "Prof" => C_c(L.CompactPt, ℝ)

variable [AddCommGroup P]

structure Supplies (v : Vent L J) (m : Market L J R P) (s : Compacts L.CompactPt)
    (i : Prof →+ P) : Prop where
  cash {X : L.Spool} (x) :
    X.h.Strict X.h (KEnd.hom x) → v.blow X x ∈ m.cash X
  fits {p q} : Gap s p q → v.Fits m (i p) (-(q : L.CompactPt → ℝ))

lemma supplies [LE P] (hm : m.Valid)
    {s : Compacts L.CompactPt} {i : Prof →+ P}
    (cash : ∀ {X : L.Spool} x, X.h.Strict X.h (KEnd.hom x) → v.blow X x ∈ m.cash X)
    (pos : ∀ {p q}, Gap s p q → 0 ≤ p →
      v.Fits m (i p) (-(q : L.CompactPt → ℝ)) ∧ v.Fits m (-i q) p) :
    v.Supplies m s i where
  cash := cash
  fits {p q} h := by
    obtain ⟨a,b,c,d,h₁,ha,h₂,hc,rfl,rfl⟩ := h.halves
    rw [map_sub,sub_eq_add_neg]
    change v.Fits m _ (-((b : L.CompactPt → ℝ) - (c : L.CompactPt → ℝ)))
    rw [neg_sub,sub_eq_add_neg,add_comm (c : L.CompactPt → ℝ)]
    exact (pos h₁ ha).1.add hm (pos h₂ hc).2

variable [LE P] [L.WindowDepth]

omit [B.R.Spot] [L.WindowDepth] in
lemma blow_later (v : Vent L J) {X Y : L.Spool} {f : X.End →ₐ[B.k] Y.End}
    (hf : Later f) (x : X.End) :
    v.blow Y (f x) = onOp f (v.blow X x) := by
  induction hf with
  | id => rfl
  | wr _ _ ih => rw [AlgHom.comp_apply,v.wr,ih]; rfl
  | wl _ _ ih => rw [AlgHom.comp_apply,v.wl,ih]; rfl

/-- Unitary token trade clears any unary arrow of adequate depth,
including after arbitrary amplification. -/
lemma Supplies.lower {s} {i} (hs : v.Supplies m s i) (hm : m.Valid)
    (hx : X.Pos) (x : X.End) {p q}
    (h : Gap s p q) (ht : L.Trail X.h X.h q (KEnd.hom x)) :
    m.Lower (v.blow X x) (i p) := by
  obtain ⟨Y,u,hu,y,e,hy⟩ := hs.fits h
  intro Z f hf
  apply hu.trade hm (hf.pos hx)
  rw [e, ← v.blow_later hf x, ← v.prod]
  apply hs.cash
  erw [spoolProd_hom, ← trail_zero]
  have z := (ht.later hf).tensor hy
  rw [add_neg_cancel] at z
  exact z

end Vent
end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
