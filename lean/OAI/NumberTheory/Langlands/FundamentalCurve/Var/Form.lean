module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Clear

/-!
# Pricing form on clear cuts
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

lemma ModeAlg.positive_form (f : M.herm ι →+ ℝ) (hf : ∀ X : M.herm ι, M.PSD X.val → 0 ≤ f X) :
    ∃ Y, M.PSD Y ∧ ∀ X, M.eval Y X.val = f X := by
  let e : M.herm ι := ⟨_, M.pd_eye.hermitian⟩
  have ne : {z : M.herm ι | M.PD z.val} ∈ 𝓝 e := M.isOpen_pd.mem_nhds M.pd_eye
  have p : ∀ᶠ z in 𝓝 (0 : M.herm ι), -f e ≤ f z ∧ f z ≤ f e := by
    have l : Tendsto (fun z => e + z) (𝓝 0) (𝓝 e) := by
      simpa using (tendsto_const_nhds (x := e)).add (continuousAt_id (x := 0)).tendsto
    have r : Tendsto (fun z => e - z) (𝓝 0) (𝓝 e) := by
      simpa using (tendsto_const_nhds (x := e)).sub (continuousAt_id (x := 0)).tendsto
    filter_upwards [l.eventually ne,r.eventually ne] with z l r
    constructor
    · rw [neg_le_iff_add_nonneg', ← map_add]
      exact hf _ (ModeAlg.PD.psd l)
    · rw [← sub_nonneg, ← map_sub]
      exact hf _ (ModeAlg.PD.psd r)
  have c := f.continuous_of_isBounded_nhds_zero p (isCompact_Icc.isBounded.subset
    (show _ ⊆ Set.Icc (-f e) (f e) from by rintro _ ⟨z,h,rfl⟩; exact h))
  obtain ⟨Y,h⟩ := M.hermPairing_bijective.surjective (f.toRealLinearMap c).toLinearMap
  have k (X : M.herm ι) : M.eval Y.val X.val = f X := DFunLike.congr_fun h X
  refine ⟨_, M.psd_of_eval Y.property (fun X hx => ?_), k⟩
  exact (k ⟨_,hx.hermitian⟩).symm ▸ hf _ hx

namespace Parlor

variable (P) in
def Difference (α : L) (X : M.herm ι) (k : ℝ) :=
  ∃ (κ C : Type) (_ : Fintype κ) (_ : Fintype C) (x : M.Rect ι κ) (y : M.Rect ι C)
    (r s : ℝ),
    P.Quoted x α r ∧ P.Quoted y α s ∧ X.val = x*xᴴ - y*yᴴ ∧ k = r-s

variable {X Y : M.herm ι}

lemma Difference.add (h : P.Difference α X K) (g : P.Difference α Y l) :
    P.Difference α (X+Y) (K+l) := by
  obtain ⟨_,_,_,_,_,_,_,_,q,t,E,rfl⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,q',t',E',rfl⟩ := g
  refine ⟨_,_,_,_,_,_,_,_,q.joint q',t.joint t',?_,by ring⟩
  change X.val + Y.val = _
  rw [E,E',gram_cols,gram_cols]
  abel

variable [MetricSpace L] [RankMetric L] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

lemma Difference.unique (v : V.Resident) (c : P.Clear α)
    (h : P.Difference α X K) (g : P.Difference α X l) : K = l := by
  obtain ⟨_,_,_,_,_,_,_,_,q,t,E,rfl⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,q',t',E',rfl⟩ := g
  rw [sub_eq_sub_iff_add_eq_add]
  apply c.same v (q.joint t') (q'.joint t)
  rwa [gram_cols,gram_cols, ← sub_eq_sub_iff_add_eq_add, ← E]

lemma Clear.form (v : V.Resident) (c : P.Clear α) :
    ∃ Z : M.Sq ι, M.PSD Z ∧ ∀ (κ : Type) (_ : Fintype κ) (x : M.Rect ι κ),
      P.Quoted x α (M.eval Z (x*xᴴ)) := by
  have h (X : M.herm ι) : ∃ k, P.Difference α X k := by
    obtain ⟨Y,Z,py,pz,E⟩ := M.diff_pd X.property
    obtain ⟨x,rfl⟩ := py.psd.gram
    obtain ⟨y,rfl⟩ := pz.psd.gram
    obtain ⟨_,q⟩ := c.quote x
    obtain ⟨_,t⟩ := c.quote y
    exact ⟨_,_,_,_,_,_,_,_,_,q,t,E,rfl⟩
  choose f hf using h
  have add (X Y) : f (X+Y) = f X + f Y :=
    (hf _).unique v c ((hf X).add (hf Y))
  let L : M.herm ι →+ ℝ := ⟨⟨f, by simpa using (add 0 0).symm⟩, add⟩
  have pos (X : M.herm ι) (p : M.PSD X.val) : 0 ≤ L X := by
    obtain ⟨_,_,_,_,_,_,_,_,q,t,E,e⟩ := hf X
    change 0 ≤ f X
    rw [e,sub_nonneg]
    exact c.compare v q t (E ▸ p)
  obtain ⟨Z,p,E⟩ := ModeAlg.positive_form L pos
  refine ⟨Z,p,fun κ _ x => ?_⟩
  obtain ⟨k,q⟩ := c.quote x
  let X : M.herm ι := ⟨_,(M.psd_gram x).hermitian⟩
  change P.Quoted _ _ (M.eval Z X.val)
  have e : L X = k := (hf X).unique v c
    ⟨_,_,_,_,_,_,_,_,q.joint q,q,by simp [X,gram_cols],by ring⟩
  rwa [E,e]

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
