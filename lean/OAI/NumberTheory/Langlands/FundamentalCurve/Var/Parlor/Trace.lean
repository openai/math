module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Walk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Flush
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Book.Expand

/-!
# Trace recovery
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
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
namespace Parlor

/-- Plain walk cut. -/
def Stroll (P : Parlor g V ι E L) (Y : M.Sq ι) (w : ℝ) (α : L) :=
  ∃ m, ∃ B : Book g ι m, ∃ T, D.Formula T ∧ P.view B T = α ∧ B.Walk T Y w

variable {Y : M.Sq ι}

lemma Stroll.plain (h : P.Stroll Y w α) : P.Plain α := by
  obtain ⟨_,B,T,ht,rfl,_⟩ := h
  exact P.plain B ht

lemma Stroll.drain (p : M.PSD Y)
    {B : Book g ι m} (r : Drain P B G) {T} (ht : D.Formula T)
    (h : B.Walk T Y (w * len N G)) : P.Stroll Y w (r.view T) := by
  obtain ⟨_,b,U,hu,e,germ⟩ := r.germ ht
  refine ⟨_,b,U,hu,e,Book.walk_iff.mpr ?_⟩
  filter_upwards [Book.walk_iff.mp h,self_mem_nhdsWithin] with z h (hz : 0 < z)
  have E := germ 0 (by rw [Book.swing_zero]; exact B.legal)
  rw [Book.swing_zero,Book.swing_zero] at E
  apply (mul_le_mul_iff_left₀ r.pos).mp
  rwa [sub_mul,E,germ _ (B.swing_legal (p.smul hz.le)),mul_assoc]

variable [SurfaceTheorem] [PriceTheorem] [Nonempty ι] (v : V.Resident)
include v

lemma spring_trace {B : Book g ι m} (ht : D.Formula T)
    (s : D.Spring X F T l u w) (bx : B.X = X)
    (h : M.sandwich B.aim (M.eye _) = F*Fᴴ) :
    ∃ β, P.Stroll (M.eye _) w β ∧ rk β ≤ u ∧ l ≤ rk (β ⊓ P.view B T) := by
  subst X
  obtain ⟨r⟩ := P.drain v.toRegulated.toAudible B s.pos
  refine ⟨_, Stroll.drain M.psd_eye r s.good (by rw [Book.Walk,h]; exact s.pace), ?_, ?_⟩
  · rw [← mul_le_mul_iff_left₀ r.pos, r.rank s.good]
    exact s.upper
  · rw [← mul_le_mul_iff_left₀ r.pos, ← r.amp ht, ← r.inf s.good (ht.amplify _),
      r.rank (s.good.inf (ht.amplify _))]
    exact s.overlap

lemma leap_trace {B : Book g ι m} (ht : D.Formula T)
    (e : J.pos ≃ ι) (S : D.Leap B.p B.c B.pos e B.X (B.aim.submatrix id e) T l u w) :
    ∃ β, P.Stroll (M.eye _) w β ∧ rk β ≤ u ∧ l ≤ rk (β ⊓ P.view B T) := by
  obtain ⟨b,h,_,_,_,bx,bf⟩ := B.expand S.e S.s' S.a' (H := S.rows.submatrix id e.symm)
    S.above S.split (by simpa using S.split_rows.submatrix id e.symm)
    S.Y_base (by
      change (S.rows.submatrix S.e.a id).submatrix id e.symm = _
      rw [S.rows_base]
      simp) S.old_p S.old_k S.old_a
  rw [← P.extend h]
  refine spring_trace v (ht.extend _) S.spring bx ?_
  rw [ModeAlg.sandwich_apply,M.mul_eye,bf,conjTranspose_submatrix,submatrix_mul_equiv]
  rfl

variable [MetricSpace L] [RankMetric L] [GrowthTheorem]

lemma near_trace (h : P.Clear α) (hw : -P.glow (M.eye _) α < w)
    (pe : 0 < ε) :
    ∃ β, P.Stroll (M.eye _) w β ∧ dist β α < 5*ε := by
  obtain ⟨J,_,⟨e⟩⟩ := exists_comb ι
  have quo := h.quote_glow v (M.eye _)
  rw [M.conjTranspose_eye,M.eye_mul] at quo
  obtain ⟨m,B,T,ht,⟨t,r⟩,⟨S⟩⟩ := recover v h.seen (quo.equiv e)
    id e (by
      classical
      intro i j ne
      change M.eye _ i _ = _
      change i ≠ e j at ne
      rw [M.eye_apply,ite_eq_right ne])
    (Eventually.and (show ∀ᶠ β in 𝓝 α, dist β α < ε from Metric.ball_mem_nhds α pe)
      (continuous_rk.continuousAt.eventually (eventually_lt_nhds (lt_add_of_pos_right _ pe))))
    (sub_lt_self _ pe) (lt_add_of_pos_right _ pe) hw
  rw [show B.aim * ((M.eye _).submatrix id e) = B.aim.submatrix id e by
    change (B.aim * M.eye _).submatrix id e = _
    rw [M.mul_eye]] at S
  obtain ⟨β,k,r',o⟩ := leap_trace (P := P) v ht e S
  refine ⟨β,k,(dist_triangle _ (P.view B T) _).trans_lt ?_⟩
  rw [dist_eq_rdist, rdist, gap, gap, inf_comm (P.view B T)]
  linarith

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
