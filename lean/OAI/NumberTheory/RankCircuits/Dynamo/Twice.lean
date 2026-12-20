module
public import OAI.NumberTheory.RankCircuits.Dynamo.Rod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

/-- Edge contribution to testing at Y instead of X, with neighbor L. -/
def work (X Y L : V.Pt) :=
  (Y.d L ^ 2 - X.d L ^ 2 - Y.d X ^ 2)/2

theorem work_le (X Y L : V.Pt) : work X Y L ≤ Y.d X * X.d L := by
  unfold work
  cash [Y.d_triangle X L]

theorem work_cs (X Y L R : V.Pt) :
    work X Y L + work Y X R + X.d Y ^ 2 ≤ X.d Y * L.d R := by
  unfold work
  rw [Y.d_comm X]
  cash [X.d_quad Y L R]

/-- Optimality in a form that includes the strong convexity gap. -/
structure Cut (F : Loss V) (a b : 𝕜) (L X R : V.Pt) : Prop where
  nonnegA : 0 ≤ a
  nonnegB : 0 ≤ b
  test (Y) : F X ≤ F Y + a*work X Y L + b*work X Y R

theorem post [A.BoxCompact] (F : Loss V) {a b : 𝕜}
    (p : 0 ≤ a) (q : 0 ≤ b) (s : 0 < a+b) (L R) :
    ∃ X, Cut F a b L X R := by
  let θ := (a+b)⁻¹
  have pos : 0 < θ := by cash
  have e : θ*a + θ*b = 1 := by cash
  obtain ⟨t,ht,te⟩ : ∃ t : ℝˢ, (0 ≤ t ∧ t ≤ 1) ∧ ρ t = θ*b := by
    have : 0 ≤ θ*b ∧ θ*b ≤ 1 := by xtrop
    exact ⟨min 1 (max 0 (θ*b).val),by trop,by rtrop only [this]⟩
  let X := (θ • F).prox (.two t ht) (triple L R L)
  refine ⟨X,p,q,?_⟩
  intro Y
  have g := (θ • F).gap (.two t ht) (triple L R L) Y
  rw [← show X = (θ • F).prox _ _ from rfl] at g
  simp only [Loss.smul_apply, max_eq_left pos.le,fid,Weights.E_two,triple,
    te,show 1-θ*b = θ*a by cash -zeta] at g
  unfold work
  rw [Y.d_comm X]
  apply le_of_mul_le_mul_left _ pos
  cash -zeta [X.d Y ^ 2 * (θ*a + θ*b)]

namespace Cut

variable {F : Loss V} {a b} {L X R}

theorem rev (h : Cut F a b L X R) : Cut F b a R X L :=
  ⟨h.nonnegB,h.nonnegA,fun Y => by cash [h.test Y]⟩

theorem d (h : Cut F a b L X R) {L' X' R'} (k : Cut F a b L' X' R') :
    (a+b)*X.d X' ≤ a*L.d L' + b*R.d R' := by
  cash [h.nonnegA,h.nonnegB,h.test X',k.test X,work_cs X X' L L',work_cs X X' R R']

/-- The right edge can be shortened and strengthened without changing
the optimizer. -/
theorem shorten [A.BoxCompact] (h : Cut F a b L X R) {t c}
    (p : 0 ≤ t) (q : t ≤ 1) (z : 0 < c) (e : c*t = b) :
    Cut F a c L X (X.seg R t) := by
  have a0 := h.nonnegA
  obtain ⟨Y,k⟩ := post F a0 z.le (by cash) L (X.seg R t)
  have inc : b*(Y.d R ^ 2 - X.d R ^ 2) ≤
      c*(Y.d (X.seg R t) ^ 2 - X.d (X.seg R t) ^ 2) := by
    rw [← e,mul_assoc,X.d_comm (X.seg R t),Pt.d_seg_start _ _ p q]
    apply mul_le_mul_of_nonneg_left _ z.le
    have tri := Y.d_triangle (X.seg R t) R
    rw [Pt.d_seg_end _ _ p q] at tri
    have g := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Pt.d_nonneg ..) tri 2) p
    cash [mul_nonneg (sub_nonneg.mpr q)
      (sq_nonneg (Y.d (X.seg R t) - t*X.d R))]
  have m := h.test Y
  have n := k.test X
  unfold work at m n
  rw [Y.d_comm X] at m
  have : Y = X := (X.d_eq_zero Y).mp (by cash [h.nonnegB]) |>.symm
  rwa [this] at k

end Cut
end OAI.NumberTheory.RankCircuits.Dynamo.RP
