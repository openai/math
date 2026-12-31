module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Compare

/-!
# Regular domain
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
lemma ModeAlg.PD.scaleAbove {X Y : M.Sq ι} (hx : M.PD X) (hy : M.PSD Y) :
    ∃ r : ℝ, 0 < r ∧ M.PSD (r • X - Y) := by
  have td : Tendsto (fun z : ℝ => X - z • Y) (𝓝[>] 0) (𝓝 X) := by
    have c : ContinuousAt (fun z : ℝ => X - z • Y) 0 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) c.tendsto
  obtain ⟨z,h,p⟩ := ((td.eventually hx.near).and (eventually_mem_nhdsWithin)).exists
  change 0 < z at p
  refine ⟨z⁻¹, inv_pos.mpr p, ?_⟩
  have k := h ((hx.hermitian).sub (hy.smul p.le).hermitian)
  simpa [smul_sub,p.ne'] using k.psd.smul (inv_pos.mpr p).le

namespace Parlor
variable [MetricSpace L]
variable (P) in
/-- Regular cut: visible, finite degree in every direction. -/
structure Clear (α : L) : Prop where
  seen : P.Seen α
  finite : ∀ z, P.main z α ≠ ⊥

lemma Clear.quote (h : P.Clear α) (x : M.Rect ι κ) : ∃ k, P.Quoted x α k :=
  ⟨_, Quoted.ofFinite (fun _ => h.finite _)⟩

variable {x : M.Rect ι κ} {y : M.Rect ι C}

omit [MetricSpace L] in
private lemma Quoted.many (q : P.Quoted x α K) (n : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (y : M.Rect ι C) (k : ℝ),
      P.Quoted y α k ∧ y*yᴴ = ((n:ℝ)+1) • (x*xᴴ) := by
  induction n with
  | zero => exact ⟨_,_,x,K,q,by simp⟩
  | succ n ih =>
    obtain ⟨C,f,y,k,t,E⟩ := ih
    exact ⟨_,_,_,_,t.joint q, by rw [gram_cols,E,Nat.cast_succ,add_smul (_+_) 1,one_smul]⟩

variable [RankMetric L] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

lemma Quoted.clear (v : V.Resident) (seen : P.Seen α)
    (q : P.Quoted x α K) (hx : M.PD (x*xᴴ)) : P.Clear α := by
  refine ⟨seen,fun z => ?_⟩
  obtain ⟨r,pr,h⟩ := hx.scaleAbove (M.psd_gram (M.col z))
  obtain ⟨n,hn⟩ := exists_nat_gt r
  obtain ⟨C,f,y,k,t,E⟩ := q.many n
  obtain ⟨l,L,_⟩ := t.compare v seen
    (by rw [E]; exact hx.smul (by positivity)) (h.trans (by
      rw [E,← sub_smul]; exact hx.psd.smul (by linarith)))
  exact L.finite ()

lemma Clear.compare (v : V.Resident) (h : P.Clear α)
    (q : P.Quoted x α K) (s : P.Quoted y α l) (d : M.PSD (x*xᴴ - y*yᴴ)) : l ≤ K := by
  obtain ⟨k,t⟩ := h.quote (M.eye _)
  obtain ⟨r,S,f⟩ := (q.joint t).compare v h.seen (y := fromCols y (M.eye _))
    (by rw [gram_cols,M.conjTranspose_eye,M.eye_mul]; exact (M.psd_gram _).add_pd M.pd_eye)
    (by simpa only [gram_cols,add_sub_add_right_eq_sub])
  rwa [S.unique (s.joint t), add_le_add_iff_right] at f

lemma Clear.same (v : V.Resident) (h : P.Clear α)
    (q : P.Quoted x α K) (s : P.Quoted y α l) (E : x*xᴴ = y*yᴴ) : K = l :=
  (h.compare v s q (by rw [E,sub_self]; exact M.psd_zero)).antisymm
    (h.compare v q s (by rw [E,sub_self]; exact M.psd_zero))

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
