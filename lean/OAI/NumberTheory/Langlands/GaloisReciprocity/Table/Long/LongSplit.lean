module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Long

/-!
# Splitting by long windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Fwd.Delivery
open scoped Ac

namespace Long

section
variable {D : Type} [Lattice D] [Ranked D] [OrderBot D]

/-- Interval defect. -/
def defect (x y z : D) := (rdist x z + rdist y z - (rk x + rk y)) / 2

lemma defect_split {x y z : D} (zero : rk (⊥ : D) = 0)
    (d : Disjoint x y) :
    defect x y z ≤ 0 ↔ z ⊓ x ⊔ z ⊓ y = z := by
  have e := rk_sup_add_rk_inf (z ⊓ x) (z ⊓ y)
  rw [(d.mono inf_le_right inf_le_right).eq_bot,zero,add_zero] at e
  have k : defect x y z = rk z - rk (z ⊓ x ⊔ z ⊓ y) := by
    rw [defect,rdist_comm x,rdist_comm y,rdist_eq,rdist_eq,e]
    linarith [rk_sup_add_rk_inf z x,rk_sup_add_rk_inf z y]
  rw [k,sub_nonpos]
  exact ⟨eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left), fun e => (congrArg rk e).ge⟩

lemma defect_le {x y z : D} (zero : rk (⊥ : D) = 0)
    (d : Disjoint x y) (h : z ⊓ x ⊔ z ⊓ y = z) (w) :
    defect x y w ≤ rdist z w := by
  have e := (defect_split zero d).mpr h
  unfold defect at *
  linarith [rdist_triangle x z w,rdist_triangle y z w]

end

variable {A : Arith} {v : A.Place} {s : Arith.Specialization v}
  {M : A.Bundle} {x y z : Windows v M} {a b c d : ℝ}

lemma rank_move (h : Mobile s x) (f : a < b) (e : d-c = b-a) :
    rk (x a b) = rk (x c d) := by
  obtain ⟨m,r,_,_,_,l⟩ := h f e
  obtain ⟨n,t,_,_,_,k⟩ := h (by linarith) e.symm
  exact le_antisymm ((r _).ge.trans (rk_strictMono.monotone l))
    ((t _).ge.trans (rk_strictMono.monotone k))

lemma splits [s.Good] {Z : M.Cut}
    (rx : Rectified x) (ry : Rectified y)
    (mx : Mobile s x) (my : Mobile s y)
    (slow : Slow fun a b => rdist (z a b) (s.sp a b M Z))
    (apart : ∀ {a b}, a < b → Disjoint (x a b) (y a b))
    (split : ∀ {a b}, a < b → z a b ⊓ x a b ⊔ z a b ⊓ y a b = z a b)
    (hab : a < b) :
    s.sp a b M Z ⊓ x a b ⊔ s.sp a b M Z ⊓ y a b = s.sp a b M Z := by
  have slow' : Slow (fun a b => defect (x a b) (y a b) (s.sp a b M Z)) := by
    intro ε e
    obtain ⟨C,h⟩ := slow ε e
    exact ⟨C,fun f => (defect_le Arith.rk_sb_bot (apart f) (split f) _).trans (h f)⟩
  apply (defect_split Arith.rk_sb_bot (apart hab)).mp
  refine slow'.nonpos ?_ ?_ hab
  · intro a b c f g
    have h := rx.dist (rectified_spec s Z) f g
    have k := ry.dist (rectified_spec s Z) f g
    unfold localize at h k
    unfold defect
    linarith [rx.add f g,ry.add f g]
  · intro a b c d f e
    unfold defect
    rw [mx.dist _ f e,my.dist _ f e, rank_move mx f e, rank_move my f e]

end Long

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
