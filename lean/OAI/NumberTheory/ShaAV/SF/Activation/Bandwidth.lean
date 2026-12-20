module

public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
public import OAI.NumberTheory.ShaFiniteness.Activation.Bandwidth
import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/- Modified from ShaFiniteness.Activation.Bandwidth; see also credits in ShaFiniteness. -/

/-!
# Two bounds using translation bandwidth

The relative rank of the discarded rows is at most 21/L², and
on the entire band the offset varies (one-sided) by at most 1/L.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA Growth Pas Op EC ParamV

variable {u : ParamV} {D : ActDataV u} {s : ℝ}

lemma band_leV (u : ParamV) {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ)) (hs : 0 < s) :
    (band n s : ℝˢ) ≤ std (21 / u.L ^ 2) * (u.k n s : ℝˢ) := by
  exact band_le u.base hn hs

section

variable {S : Obj.{0}} [HIdx S] {k : ℕˢ}
    (p : HP S (HFin k)) (h : ℕˢ)
    {K G : Type} [Field K] [Group G]

private lemma high_rankV [Nonempty S] {r : ℝ} (hr : 0 ≤ r)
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

variable (W : WorkshopV D s)

lemma WorkshopV.high_rank :
    (mask (highRows W.probe (band D.n s)) : D.script.R).rank ≤ 21 / u.L ^ 2 :=
  Jets.high_rankV _ _ (by positivity) (band_leV u (Fits.large D.S) W.pos)

variable {N : ℕ} [NeZero N]

private lemma bucket_boundV {k : ℕ} (x y : Fin k) (d : ℝ)
    (h : (x.val : ℝ) ≤ y.val + d*k) :
    tilt N (bucketStd N k y) ≤ tilt N (bucketStd N k x) + (r0*d + r0/N) := by
  have hk := Fin.pos x
  have hr : 0 < r0 := by norm_num [r0,C0]
  have : -(r0 * y.val / k) ≤ -(r0 * x.val / k) + r0*d := by field_simp; linarith
  linarith [(bucketStd_tilt_bounds N x).1, (bucketStd_tilt_bounds N y).2]

lemma WorkshopV.band_tilt (fine : u.P ^ (100*A) ≤ N) {x y : D.S}
    (h : hval (W.probe x) ≤ hval (W.probe y) + band D.n s) :
    let b := W.label N
    ★(tilt N (b y) ≤ tilt N (b x) + 1 / u.L) := by
  have bh := band_leV u (Fits.large D.S (n := D.n)) W.pos
  have c : r0 * (21 / u.L ^ 2) + r0 / N ≤ 1 / u.L := by money
  unfold label
  generalize W.probe = p at h ⊢
  dsimp only
  standardize with bh h
  refine (bucket_boundV _ _ (21 / u.L ^ 2) ?_).trans (add_le_add le_rfl c)
  exact le_trans (by exact_mod_cast h) (add_le_add le_rfl bh)

end OAI.NumberTheory.ShaFiniteness.Jets
