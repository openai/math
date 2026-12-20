module
public import OAI.NumberTheory.RankCircuits.Flags.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Sync

open Arena NSA Growth

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable (X Y Z U : V.Pt) (r : V.Aut)

/-- Working distance length; abuse of notation, via residue section. -/
def len : ℝˢ := (X.d Y).val

@[trop_unfold] def dsq : ℝˢ := len X Y ^ 2

@[scoped trop_trigger len] theorem len_nonneg : 0 ≤ len X Y := by
  unfold len; exact_mod_cast X.d_nonneg Y

theorem len_symm : len X Y = len Y X := by unfold len; rw [X.d_comm Y]

theorem len_tri : len X Z ≤ len X Y + len Y Z := by
  unfold len; exact_mod_cast X.d_triangle Y Z

theorem len_gap : |len X Z - len Y U| ≤ len X Y + len Z U := by
  unfold len; exact_mod_cast X.abs_d_sub_pair Y Z U

@[simp] theorem len_self : len X X = 0 := by simp [len]
@[simp] theorem len_aut : len (r X) (r Y) = len X Y := by unfold len; rw [r.embeds.d]
@[simp] theorem dsq_self : dsq X X = 0 := by simp [dsq]
@[simp] theorem dsq_aut : dsq (r X) (r Y) = dsq X Y := by simp [dsq]

theorem dsq_symm : dsq X Y = dsq Y X := by unfold dsq; rw [len_symm]

theorem dsq_quad :
    dsq X U + dsq Y Z ≤ dsq X Z + dsq Y U + dsq X Y + dsq Z U := by
  have : dsq X U + dsq Y Z ≤ dsq X Z + dsq Y U + 2 * len X Y * len Z U := by
    unfold dsq len; exact_mod_cast X.d_quad Y Z U
  unfold dsq at *
  linarith [sq_nonneg (len X Y - len Z U)]

def half := X.seg Y (1/2)

theorem half_aut : r (half X Y) = half (r X) (r Y) := r.embeds.seg ..

theorem len_half : len (half X Y) Z ≤ (len X Z + len Y Z)/2 := by
  unfold len half
  norm_cast
  linarith [X.d_seg Y Z (t := 1/2) (by norm_num) (by norm_num)]

theorem len_disp_half :
    len (half X Y) (r (half X Y)) ≤ (len X (r X) + len Y (r Y))/2 := by
  rw [half_aut]
  unfold len half; norm_cast
  linarith [X.d_seg_diag Y (r X) (r Y) (t := 1/2) (by norm_num) (by norm_num)]

theorem dsq_half :
    4 * dsq (half X Y) Z + dsq X Y ≤ 2*(dsq X Z + dsq Y Z) := by
  unfold dsq len half; norm_cast
  linarith [X.d_seg_sq Y Z (t := 1/2) (by norm_num) (by norm_num)]

theorem dsq_disp_half :
    4 * dsq (half X Y) (r (half X Y)) + 2*dsq X Y ≤
      dsq X (r X) + dsq X (r Y) + dsq Y (r X) + dsq Y (r Y) := by
  rw [half_aut]
  have b := dsq_half (r X) (r Y) (half X Y)
  rw [dsq_aut,dsq_symm,dsq_symm (r X),dsq_symm (r Y)] at b
  linarith [dsq_half X Y (r X),dsq_half X Y (r Y)]

theorem dsq_close {a : ℝˢ} {X Y Z U : V.Pt}
    (h : len X Y ≺ₐ[a] 1) (k : len Z U ≺ₐ[a] 1) (m : len X Z ≼ₐ[a] 1) :
    dsq X Z =ₐ[a] dsq Y U := by
  trop +ring [len_gap X Y Z U,(len X Z - len Y U)*(len X Z + len Y U)]

private theorem tails (a : g.R) :
    X.tail (r X) a ^ 2 + (r X).tail X (-a) ^ 2 = X.d (r X)^2 + a^2 * V.mass := by
  rw [Pt.tail_sum,Pt.d_shift_sq,r.embeds.tr]
  ring

theorem hinge_discrepancy (a : g.R) :
    ((X.tail (r X) a).val - (Y.tail (r Y) a).val)^2 +
      4*dsq (half X Y) (r (half X Y)) ≤ 2*(dsq X (r X) + dsq Y (r Y)) := by
  unfold dsq len
  norm_cast
  have one := pow_le_pow_left₀ (Pt.tail_nonneg ..)
    (X.tail_seg (r X) Y (r Y) a (t := 1/2) (by norm_num) (by norm_num)) 2
  have two := pow_le_pow_left₀ (Pt.tail_nonneg ..)
    ((r X).tail_seg X (r Y) Y (-a) (t := 1/2) (by norm_num) (by norm_num)) 2
  rw [← r.embeds.seg] at one two
  unfold half
  linarith [tails X r a, tails Y r a, tails (X.seg Y (1/2)) r a,
    sq_nonneg ((r X).tail X (-a) - (r Y).tail Y (-a))]

end OAI.NumberTheory.RankCircuits.Igneous.Sync
