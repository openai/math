module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSearch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Source
public import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-! # Existence of generating anchors -/

public section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep Groups MumfordTate

variable [RealizationKit] (pp : PP) [SysFacts pp]

theorem geometric_anchor {A : Cell (SchFT ℚ)} {i : ℤ} {n : Type}
    [DecidableEq n] [Fintype n] (f : A.Frames (algebraMap ℚ ℂ) i n) :
    Geometric pp ⊥ (f.anchor pp) :=
  (sysRule pp ⊥).closed.sum ((sysRule pp ⊥).geometric_rat _)
    ((sysRule pp ⊥).closed.dual (geometric_tateSys pp))

variable [FrameRule.Reduction]

theorem rich [CellEnum]
    (closed : GeoClosed (Geometric pp))
    (comparison : AllSys (Geometric pp) (fun _ _ _ _ _ X => X.ComparisonResults)) :
    Rich pp where
  closed := closed
  comparison := comparison
  proper a K _ := closed.base (geometric_anchor pp a.frame) bot_le
  generated := by
    intro K _ n _ _ X hX
    have hnat := sysRule_natural pp (nf_le_qbar K)
    obtain ⟨A,i,r,ht,m,f,hf⟩ := (FrameRule.Reduction.sources hnat
      (reads_tateSys pp (nf_le_qbar K) .rat)).proper hX
    obtain ⟨A,rfl⟩ := SCell.surj A
    obtain ⟨d,b,hb⟩ := A.obj.exists_integralBasis (Sp.pt (algebraMap ℚ ℂ)) i
    let g := Cell.Frames.ofB b
    refine ⟨⟨A,i,d,g,ht,hb⟩,?_⟩
    change X.GeneratedBy ((g.anchor pp).base bot_le)
    rw [Cell.Frames.anchor, RSys.base_sum, Cell.Frames.base_sys, RSys.base_dual]
    let Y := (g.sys pp K).sum (tateSys.base (show ⊥ ≤ K from bot_le)).dual
    have h := Y.tensorClosed_principal
    obtain ⟨hg,htate⟩ := h.sum_iff.mp Y.principal_self
    refine h.subquotient (h.tateTwist (h.mono hg (hnat.change .rat f g) ?_)
      (h.dual_iff.mp htate) r) hf
    refine Function.LeftInverse.injective
      (g := ((f.b.toMatrix g.b).map (algebraMap ℚ ℂ)).mulVec) (fun x => ?_)
    rw [mulVec_mulVec, ← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix]
    simp

end OAI.NumberTheory.Transcendence.Effective.Anchor
