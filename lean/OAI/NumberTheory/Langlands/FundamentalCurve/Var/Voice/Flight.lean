module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Season

/-!
# Auxiliary path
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

def ModeShift {i j : Type} [Fintype j] (X : M.Sq i) (F : M.Rect i j) (r : ℝ) :=
  X + r • (F * Fᴴ)

namespace Coil

variable (c : V.Coil J δ n) (m : Machine D.P)

abbrev fore := (m.plus c.B).plus J

abbrev aft := D.turret (m.plus c.B) J

abbrev p := D.spire (m.plus c.B).A J

abbrev port : m.Emb (c.fore m) :=
  (Machine.Emb.plus m c.B).trans (.plus _ J)

abbrev starboard : m.Emb (c.aft m) :=
  (Machine.Emb.plus m c.B).trans (D.climb _ J)

end Coil

namespace Season
variable {c : V.Coil J δ n}
variable (s : Season c m X F R ε μ H q)

abbrev before (r) := M.pre ε s.t q X F (Real.sqrt δ) c.P c.R r

abbrev after (r) := M.post ε s.t q X F (Real.sqrt δ) c.P c.R r

abbrev fin := M.gain (B := c.B.pos) s.t F (Real.sqrt δ) c.P

lemma cross {r} (h : D.Legal (c.fore m) (s.before r)) (hr : 0 < r) :
    D.Cross (c.fore m) (c.p m) (s.before r) (s.after r) := by
  refine ⟨h,D.spire_spread _ _, ?_, ?_⟩
  · rw [D.spire_queries,M.resp_pre]
    exact M.pd_eye.smul (mul_pos (pow_pos s.speed _) hr)
  · rw [D.spire_queries]
    exact (M.install_pre _ _ _ _ _ s.speed.ne' hr c.phase).symm

lemma leftC : D.Cross (c.fore m) (c.p m) (s.before R) (s.after R) :=
  s.cross s.legalL s.toYear.Rp

lemma rightC : D.Cross (c.fore m) (c.p m) (s.before (1-ε)) (s.after (1-ε)) :=
  s.cross s.legalR s.ep'

lemma sub (r r') : s.after r =
    ModeShift (s.after r') s.fin (δ/r - δ/r') := by
  have h := M.post_sub ε q X F c.R r s.speed.ne' (Real.sqrt_pos.mpr c.hδ).ne' c.phase' r'
  rw [Real.sq_sqrt c.hδ.le] at h
  rw [ModeShift,add_comm]
  exact sub_eq_iff_eq_add.mp h

lemma base (r) :
    (s.after r).submatrix (D.climb (m.plus c.B) J).a (D.climb (m.plus c.B) J).a =
      M.attach (ModeShift X F (δ/r)) 0 (M.cushion ε q c.R 0) := by
  rw [after,ModeAlg.post, Real.sq_sqrt c.hδ.le]; rfl

lemma after_project (r) :
    (s.after r).submatrix (c.starboard m).a (c.starboard m).a = ModeShift X F (δ/r) := by
  rw [after,ModeAlg.post, Real.sq_sqrt c.hδ.le]; rfl

lemma right_base :
    (s.before (1-ε)).submatrix Sum.inl Sum.inl = c.rim X F q := by
  rw [before,ModeAlg.pre,ModeAlg.cushion,sub_add_cancel,sub_self,zero_smul,sub_zero]
  rfl

include s in
lemma roomy : c.Roomy m X F q := by
  unfold Coil.Roomy
  rw [← s.right_base]
  exact s.legalR.restrict (.plus (m.plus c.B) J)

end Season
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
