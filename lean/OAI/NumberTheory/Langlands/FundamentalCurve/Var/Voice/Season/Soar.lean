module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Leap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Season.Vessel

/-!
# From endpoint escrow balance to a spring
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Voice
open Arc Filter Topology
variable {R ε μ : ℝ}

namespace Season
variable {c : V.Coil J δ n}
variable (s : Season c m X F R ε μ H q)
variable (b : V.Stamp q (1+H/n))

variable {p k} {ι : Type} [Fintype ι] {a : m.A.pos → ι} {j : J.pos → ι}
variable {l u w : ℝ}
variable [SurfaceTheorem]
include s

/-- Given a high enough escrow balance at the right endpoint, find a
high-slope template in extended frame with the original covariance.
Here T drives the escrow and U is the (possibly coarser, earlier)
approximation for overlap. -/
lemma soar (S : D.Stack m p k) (ht : D.Formula T) (hu : D.Formula U)
    (x : M.Split a a X) (f : M.Split a j F)
    (top : D.mass T X + 2*μ*len N E ≤ u)
    (bot : l ≤ D.mass U (ModeShift X F (δ/(1-ε))) -
      (1+μ) * (D.short U T X * ceilingFee J H) - 2*μ*len N E)
    (high : D.mass T X - c.balance b X F T + 5*μ*len N E <
      (δ/(1-ε) - δ/R) * w) :
    Nonempty (D.Leap p k a j X F U l u w) := by
  obtain ⟨v⟩ := s.vessel b ht
  have gp : 0 < M.crop J.pos ε := Real.rpow_pos_of_pos s.ep _
  let r := δ/(1-ε) - δ/R
  have pr : 0 ≤ r := sub_nonneg.mpr
    (div_le_div_of_nonneg_left c.hδ.le s.ep' s.left)
  have build : ∃ z ∈ Set.Icc 0 r,
      Nonempty (D.Spring (ModeShift (s.after R) s.fin z) s.fin
        (U.extend (c.starboard m)) l u w) := by
    have hi : (D.mass T X + 2*μ*len N E) - (c.balance b X F T - 3*μ*len N E) < r * w := by
      unfold r; linarith only [high]
    refine spring_min s.leftC.post (hu.extend _) v.formula ((s.amp_len b).symm ▸ gp)
      ?_ pr ?_ ?_
    · rw [s.amp_len b]
      exact (s.upper b ht v).trans (mul_le_mul_of_nonneg_right top gp.le)
    · rw [s.amp_len b,← s.sub]
      exact (mul_le_mul_of_nonneg_right bot gp.le).trans (s.overlap b ht v hu)
    · rw [s.amp_len b,← s.sub]
      refine (sub_le_sub (s.upper b ht v) (s.lower b ht v)).trans_lt ?_
      rw [← sub_mul]
      exact mul_lt_mul_of_pos_right hi gp
  obtain ⟨z,hz,⟨g⟩⟩ := build
  let S' := (S.plus (A := c.B) (fun _ => token)).turret J
  let h := Sum.elim (Sum.elim a (j ∘ c.col)) j
  have sp : M.Split h j s.fin :=
    f.gain (c.splitP j)
  have sy : M.Split h h (s.after R) :=
    x.post _ _ f (c.splitP j) (c.splitR j)
  refine Leap.restore (z := δ/R+z) ?_ ((S.legal_iff _).mp s.legal)
    (add_nonneg (div_nonneg c.hδ.le s.toYear.Rp.le) hz.1) hu
  refine ⟨_,_,_,h,S',c.starboard m,_,_,
    (S'.legal_iff _).mp (s.leftC.post.mode s.fin hz.1),
    sy.add ((sp.mul sp.adj).smul _),sp,?_,rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, g⟩
  change (s.after R).submatrix (c.starboard m).a (c.starboard m).a +
    z • (F*Fᴴ) = _
  rw [s.after_project,ModeShift,ModeShift,add_smul,add_assoc]

end Season
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
