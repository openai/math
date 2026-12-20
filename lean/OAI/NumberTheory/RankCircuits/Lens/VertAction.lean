/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Stability
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable (z : Station) {X : z.C.Obj}

/-- A vertical matrix action on a cold object. -/
structure VertAction (v : z.mat → X ⟶ₕ X) : Prop where
  legal : Legal v
  one : v 1 = Hom.id X
  zero : v 0 = 0
  mul {A B} : z.Cheap A → z.Cheap B → v (A*B) = (v A).comp (v B)
  add {A B} : z.Cheap A → z.Cheap B → v (A+B) = v A + v B
  full {A} : z.Cheap A → z.Full A → (v A).Bijective

/-- Vertical action commuting with radial projections. -/
structure RadialAction (P : RadialView X) (v : z.mat → X ⟶ₕ X) : Prop
    extends VertAction z v where
  comm {A} : z.Cheap A → ∀ x, (P x).comp (v A) = (v A).comp (P x)

theorem Station.action {s} (hs : z.Live s) :
    RadialAction z (z.rad s) (z.ver s) where
  legal := by legal
  one := z.ver_one hs
  zero := z.ver_zero hs
  mul := z.ver_mul hs
  add := z.ver_add hs
  full := z.ver_full hs
  comm := z.rad_ver hs

variable {z} {X₂ : z.C.Obj}
variable {P : RadialView X} {v : z.mat → X ⟶ₕ X} {A : z.mat}
variable {Q : RadialView X₂} {w : z.mat → X₂ ⟶ₕ X₂}

theorem VertAction.prod (h : VertAction z v) (k : VertAction z w) :
    VertAction z (fun A => (v A).prod (w A)) where
  legal := by have hv : Legal v := h.legal; have hw : Legal w := k.legal; legal
  one := by ext <;> simp [h.one,k.one]
  zero := by ext <;> simp [h.zero,k.zero]
  mul a b := by ext <;> simp [h.mul a b,k.mul a b]
  add a b := by ext <;> simp [h.add a b,k.add a b]
  full a f := by
    obtain ⟨i,s⟩ := h.full a f
    obtain ⟨i',s'⟩ := k.full a f
    constructor
    · intro o x y e
      simp [Obj.El.ext_iff] at e
      exact Obj.El.ext (i e.1) (i' e.2)
    · intro o x
      obtain ⟨y,hy⟩ := s x.fst; obtain ⟨z,hz⟩ := s' x.snd
      exact ⟨y.pair z, by simp [hy,hz]⟩

theorem VertAction.scalar_comm (h : VertAction z v)
    (a : z.Cheap A) {c} (hc : z.Cheap (z.scalar c)) :
    (v (z.scalar c)).comp (v A) = (v A).comp (v (z.scalar c)) := by
  rw [← h.mul hc a,← h.mul a hc,z.scalar_comm]

theorem VertAction.smul (h : VertAction z v)
    (a : z.Cheap A) {c} (hc : z.Cheap (z.scalar c)) :
    v (c • A) = (v (z.scalar c)).comp (v A) := by
  rw [← h.mul hc a,z.scalar_mul_matrix]

theorem VertAction.scalar_bijective (h : VertAction z v)
    {c} (hc : z.Cheap (z.scalar c)) (p : c ≠ 0) :
    (v (z.scalar c)).Bijective :=
  h.full hc (z.full_scalar p)

theorem VertAction.pow_bijective (h : VertAction z v)
    {p : HPrime} {e : ℤˢ} (hc : z.Cheap (z.powMat p e)) :
    (v (z.powMat p e)).Bijective := by
  refine h.scalar_bijective hc ?_
  standardize
  exact zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)

namespace RadialAction

theorem apply_comm (h : RadialAction z P v) (a : z.Cheap A)
    (x : ℝˢ) {o} (u : X.El o) : P x (v A u) = v A (P x u) := by
  simpa using Hom.congr (h.comm a x) u

theorem slice_comm (h : RadialAction z P v) (a : z.Cheap A) (x y : ℝˢ) :
    (P.slice x y).comp (v A) = (v A).comp (P.slice x y) := by
  ext; simp [RadialView.slice,h.apply_comm a]

theorem prod (h : RadialAction z P v) (k : RadialAction z Q w) :
    RadialAction z (P.prod Q) (fun A => (v A).prod (w A)) where
  toVertAction := h.toVertAction.prod k.toVertAction
  comm a x := by ext <;> simp [RadialView.prod,h.apply_comm a,k.apply_comm a]

end RadialAction
end OAI.NumberTheory.RankCircuits.Square
