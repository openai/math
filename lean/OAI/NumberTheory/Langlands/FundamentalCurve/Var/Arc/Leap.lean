module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Reel

/-!
# Leap: a spring on extended split display, exact covariance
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
namespace Arc
open Voice Rule Filter Topology
variable {l u w : ℝ}

variable {ι : Type} [Fintype ι]

variable (D) in
/-- Restore the original covariance exactly after the auxiliary step.
Some extra anchors and variation rows are necessary. -/
structure Leap (p : m.A.pos → Bool) (k : m.A.pos → Bonus N) (a : m.A.pos → ι)
    (j : J.pos → ι) (X : M.Sq m.A.pos) (F : M.Rect m.A.pos J.pos)
    (T : Rule m E) (l u w : ℝ) where
  d : Machine D.P
  p' : d.A.pos → Bool
  k' : d.A.pos → Bonus N
  a' : d.A.pos → ι
  s' : D.Stack d p' k'
  e : m.Emb d
  Y : M.Sq d.A.pos
  rows : M.Rect d.A.pos J.pos
  above : M.Above Y p'
  split : M.Split a' a' Y
  split_rows : M.Split a' j rows
  Y_base : Y.submatrix e.a e.a = X
  rows_base : rows.submatrix e.a id = F
  old_p : ∀ i, p' (e.a i) = p i
  old_k : ∀ i, k' (e.a i) = k i
  old_a : ∀ i, a' (e.a i) = a i
  spring : D.Spring Y rows (T.extend e) l u w

namespace Leap

variable {p k} {a : m.A.pos → ι} {j : J.pos → ι}
variable (r : D.Leap p k a j X F T l u w)

omit [Fintype ι] in
lemma legal : D.Legal r.d r.Y := (r.s'.legal_iff _).mpr r.above

omit [Fintype ι] in
lemma free (s : D.Stack m p k) : D.Free r.e := s.free r.s' _ r.old_p

lemma restore [SurfaceTheorem] {z : ℝ} (r : D.Leap p k a j (ModeShift X F z) F T l u w)
    (hx : M.Above X p) (hz : 0 ≤ z) (ht : D.Formula T) :
    Nonempty (D.Leap p k a j X F T l u w) := by
  have eq : ModeShift X F z - (Real.sqrt z • F) * (Real.sqrt z • F)ᴴ = X := by
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.mul_self_sqrt hz,ModeShift,add_sub_cancel_right]
  have hf : M.Split (r.a' ∘ r.e.a) j F :=
    by simpa only [r.rows_base,Function.comp_id] using r.split_rows.submatrix r.e.a id
  obtain ⟨G,g,ge,pg⟩ := (r.split.sub (M.split_floor r.a' r.p')).extend_columns r.above.diff
    (hb := hf.smul (Real.sqrt z)) (by
      rw [submatrix_sub,Pi.sub_apply,Pi.sub_apply,r.Y_base,M.floor_submatrix _ r.e.a.injective,
        show r.p' ∘ r.e.a = p from funext r.old_p,sub_right_comm, eq]
      exact hx.diff)
  let Z := r.Y - G*Gᴴ
  have hZ : M.Above Z r.p' := by rwa [ModeAlg.Above,sub_right_comm]
  obtain ⟨t,hR,pt⟩ := (((hZ.restore G).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  let s := r.s'.plus (A := J) (fun _ => token)
  have ξ : D.Spring (Z+G*Gᴴ) r.rows (T.extend r.e) l u w := by
    rw [sub_add_cancel]; exact r.spring
  obtain ⟨σ⟩ := ξ.rewind (r.s'.free (r.s'.turret J) _ (fun _ => rfl))
    ((s.legal_iff _).mpr hR) pt (ht.extend r.e)
  refine ⟨⟨_,_,_,_,s,r.e.trans (.plus _ J),_,_,hR,
    (r.split.sub (g.mul g.adj)).restore _ g,
    r.split_rows.rows (M.split_zero j j),?_,r.rows_base,r.old_p,r.old_k,r.old_a,σ⟩⟩
  change r.Y.submatrix r.e.a r.e.a -
    G.submatrix r.e.a id * (G.submatrix r.e.a id)ᴴ = X
  rw [ge,r.Y_base,eq]

end Leap
end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
