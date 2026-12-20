module

public import OAI.NumberTheory.RankCircuits.Flags.UI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp


open NSA Growth
open Arena.Pt

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- Tail bill of (typically positive) size c. -/
def Bill (X Y : V.Pt) (c : ℝˢ) : Prop :=
  ∀ ⦃a : g.R⦄, 0 ≤ a → c ≺ a.val →
    (X.tail Y (-a)).val ≺ c ∧ (Y.tail X (-a)).val ≺ c

namespace Bill

variable {X Y Z : V.Pt} {c : ℝˢ}

theorem symm (h : Bill X Y c) : Bill Y X c := fun _ p q => (h p q).symm

theorem ui (h : Bill X Y c) (b : c ≼ 1) : X.UI Y where
  pos := by intro a p q; rtrop [h p]
  neg := by intro a p q; rtrop [h p]

theorem of_tiny (h : (X.d Y).val ≺ c) : Bill X Y c := by
  intro a p _
  constructor
  · rtrop [X.tail_mono Y X Y le_rfl le_rfl (neg_nonpos.mpr p), X.tail_le_d Y]
  · rtrop [Y.tail_mono X Y X le_rfl le_rfl (neg_nonpos.mpr p), Y.tail_le_d X, X.d_comm Y]

theorem trans (hx : Bill X Y c) (hy : Bill Y Z c) : Bill X Z c := by
  intro a p q
  have r := X.tail_triangle Y Z (-(a/2)) (-(a/2))
  have s := Z.tail_triangle Y X (-(a/2)) (-(a/2))
  rw [show -(a/2) + -(a/2) = -a by ring] at r s
  rtrop [hx (a:=a/2), hy (a:=a/2)]


theorem weaken {d : ℝˢ} (h : Bill X Y c) (w : c ≼ d) : Bill X Y d := by
  intro a p q
  trop [h p]

theorem right (h : Bill X Y c) (Z : V.Pt) : Bill (X+Z) (Y+Z) c := by
  intro a p q
  have k : Z.tail Z 0 = 0 := by
    rw [tail_eq_zero, shift_zero]
  have r := X.tail_add Y Z Z (-a) 0
  have s := Y.tail_add X Z Z (-a) 0
  rw [k,add_zero,add_zero] at r s
  rtrop [h p q]

theorem chord {t : g.R} {d : ℝˢ}
    (h : Bill X Y c) (p : 0 ≤ t) (u : t ≤ 1)
    (w : t.val * c ≼ d) (pd : 0 < d) :
    Bill X (X.seg Y t) d := by
  rcases p.eq_or_lt with rfl|pt
  · simpa using (of_tiny (X:=X) (Y:=X) (c:=d) (by rw [d_self]; rtrop))
  intro a pa q
  have k : X.tail X 0 = 0 := by rw [tail_eq_zero, shift_zero]
  have r := X.tail_seg_var X X Y 0 (-(a/t)) p u
  have s := X.tail_seg_var X Y X 0 (-(a/t)) p u
  rw [k,seg_self,mul_zero,zero_add,mul_neg,mul_div_cancel₀ _ pt.ne'] at r s
  rtrop [h (a:=a/t)]

end Bill

end OAI.NumberTheory.RankCircuits.Ramp
