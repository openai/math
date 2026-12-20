module

public import OAI.NumberTheory.RankCircuits.Flags.Curvature

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Arena

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable (X Y T F : V.Pt) {m s opt cost : g.R}

/-- Interpolate two tests. `opt` is the through-s optimum objective
with squared-distance coefficient m/2 and reference X, at Y.
`probe` is what results by charging linearly interpolated raw costs at the
segment toward F; `cost` is raw cost at F. Only need moderate X-T distance.
-/
theorem probe_evi (hm : 0 ≤ m) (modm : m ≼ₐ[s] 1) (modt : X.d T ≼ₐ[s] 1)
    (probe : ∀ t ∈ Set.Icc (0:g.R) 1,
      opt ≤ₐ[s]
        (1-t)*(opt - m/2 * Y.d X ^ 2) + t*cost + m/2 * (Y.seg F t).d X ^ 2) :
    opt + m/2 * (T.d Y ^ 2 - T.d X ^ 2 - Y.d X ^ 2)
    ≤ₐ[s] cost + m/2 * F.d T ^ 2 := by
  let δ := (opt + m/2 * (T.d Y ^ 2 - T.d X ^ 2 - Y.d X ^ 2))
    - (cost + m/2 * F.d T ^ 2)
  by_contra h
  have pos : 0 < δ := by unfold δ; trop
  have nd : 1 ≼ₐ[s] δ := by unfold δ; trop
  let t := min (1/2) (δ/(2*m*X.d T ^ 2+1))
  have tp : 0 ≤ t := by cash -zeta unfold [t]
  have th : t ≤ 1/2 := min_le_left ..
  have ts : t*(2*m*X.d T ^ 2+1) ≤ δ :=
    (le_div_iff₀ (by cash)).mp (min_le_right ..)
  have nt : 1 ≼ₐ[s] t := by unfold t; trop
  have a : F.d X ^ 2 + T.d Y ^ 2 - T.d X ^ 2 - Y.d X ^ 2 -
      F.d T ^ 2 - (1-t)*Y.d F ^ 2 ≤ 2*t*X.d T ^ 2 := by
    have e := F.d_quad Y T X
    rw [Y.d_comm T, F.d_comm Y,T.d_comm X] at e
    rw [T.d_comm X]
    -- quadratic as convex combination t
    have : 0 ≤ 1 - 2*t := by cash -zeta
    linear_combination e + (1-2*t)*sq_nonneg (Y.d F-X.d T) +
      t*sq_nonneg (Y.d F-2*X.d T)
  have b : (1-t)*(opt - m/2 * Y.d X ^ 2) + t*cost + m/2 * (Y.seg F t).d X ^ 2
      ≤ opt - t*δ/2 := by
    unfold δ
    unfold δ at ts
    linear_combination
      (m/2) * Y.d_seg_sq F X tp (by cash -zeta) +
      (m/2*t) * a + (t/2) * ts + 1/2 * sq_nonneg t
  have j := (probe t ⟨tp,by cash -zeta⟩).trans (.of_le b)
  trop
