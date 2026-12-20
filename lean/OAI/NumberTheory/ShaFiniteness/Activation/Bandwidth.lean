module

public import OAI.NumberTheory.ShaFiniteness.Arch.Interface
import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/-!
# Two bounds using translation bandwidth

The relative rank of the discarded rows is at most 21/L², and
on the entire band the offset varies (one-sided) by at most 1/L.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA Growth Pas Op EC Param

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}

lemma band_le (u : Param) {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) :
    (band n s : ℝˢ) ≤ std (21 / u.L ^ 2) * (u.k n s : ℝˢ) := by
  have hm : 1 ≤ (n : ℝˢ) * std s := by trop [show (0 : ℝˢ) < std s from std_strictMono hs]
  have h := (u.k_sized hn hs).lower
  standardize with h hm
  have hl := u.L_pos
  calc
    _ ≤ 20 * s * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 21 * s * n := by linarith
    _ = (21 / u.L ^ 2) * ((n:ℝ) * (s*u.L^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

section

variable {S : Obj.{0}} [HIdx S] {k : ℕˢ}
    (p : HP S (HFin k)) (h : ℕˢ)
    {K G : Type} [Field K] [Group G]

def highRows : IPred S := icomp (★(fun x => x.val < h) : IPred (HFin k)) (hpGet p)

lemma high_low :
    mask (highRows p h) + mask (lowRows p h) = (1 : Op S K G) := by
  unfold highRows
  standardize
  rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [Function.comp_apply]
  split_ifs <;> first | omega | simp

private lemma high_rank [Nonempty S] {r : ℝ} (hr : 0 ≤ r)
    (hk : (h:ℝˢ) ≤ std r * k) :
    (mask (highRows p h) : Op S K G).rank ≤ r := by
  rw [highRows, ← inflate_mask, rank_inflate]
  refine ((rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  rw [rawRank_mask, hcard_hFin]
  standardize with hk
  refine div_le_of_le_mul₀ (by positivity) hr (le_trans ?_ hk)
  exact_mod_cast show (Nat.card {x : Fin k // x.val < h}) ≤ h by
    simpa using Nat.card_le_card_of_injective
      (fun x : {x : Fin k // x.val < h} => (⟨x.val.val, x.property⟩ : Fin h))
      (fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val h) e)))

end

variable (W : Workshop D s)

lemma Workshop.high_rank :
    (mask (highRows W.probe (band D.n s)) : D.script.R).rank ≤ 21 / u.L ^ 2 :=
  Jets.high_rank _ _ (by positivity) (band_le u (Fits.large D.S) W.pos)

variable {N : ℕ} [NeZero N]

private lemma bucket_bound {k : ℕ} (x y : Fin k) (d : ℝ)
    (h : (x.val : ℝ) ≤ y.val + d*k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + (r0*d + r0/N) := by
  have hk := Fin.pos x
  have hr : 0 < r0 := by norm_num [r0,C0]
  have : -(r0 * y.val / k) ≤ -(r0 * x.val / k) + r0*d := by field_simp; linarith
  linarith [(bucketStd_tilt_bounds N x).1, (bucketStd_tilt_bounds N y).2]

lemma Workshop.band_tilt (fine : u.P ^ (100*A) ≤ N) {x y : D.S}
    (h : hval (W.probe x) ≤ hval (W.probe y) + band D.n s) :
    let b := W.label N
    ★(tilt N (b y) ≤ tilt N (b x) + 1 / u.L) := by
  have bh := band_le u (Fits.large D.S (n := D.n)) W.pos
  have c : r0 * (21 / u.L ^ 2) + r0 / N ≤ 1 / u.L := by money
  unfold label
  generalize W.probe = p at h ⊢
  dsimp only
  standardize with bh h
  refine (bucket_bound _ _ (21 / u.L ^ 2) ?_).trans (add_le_add le_rfl c)
  exact le_trans (by exact_mod_cast h) (add_le_add le_rfl bh)

end OAI.NumberTheory.ShaFiniteness.Jets
