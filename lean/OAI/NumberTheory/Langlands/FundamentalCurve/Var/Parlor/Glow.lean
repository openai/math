module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Form

/-!
# Degree field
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
variable (P)

def Represents (α : L) (Z : M.Sq ι) :=
  M.PSD (-Z) ∧ ∀ (κ : Type) (_ : Fintype κ) (x : M.Rect ι κ),
      P.Quoted x α (- M.eval Z (x*xᴴ))

open Classical in
def form (α : L) :=
  if h : ∃ Z, P.Represents α Z then h.choose else (0 : M.Sq ι)

def glow (X : M.Sq ι) (α : L) := M.eval (P.form α) X

variable {P}
variable [MetricSpace L] [RankMetric L]
variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

namespace Clear
variable (h : P.Clear α) (v : V.Resident)
include h v

lemma rep : P.Represents α (P.form α) := by
  obtain ⟨Z,p,E⟩ := h.form v
  have r : ∃ Z, P.Represents α Z := by
    refine ⟨-Z,by simpa, fun κ _ x => ?_⟩
    rw [M.eval_comm,map_neg,neg_neg,M.eval_comm]
    exact E _ _ _
  rw [Parlor.form,dite_eq_left r]
  exact r.choose_spec

lemma herm : (P.form α).IsHermitian := by
  simpa using (h.rep v).1.hermitian.neg

lemma quote_glow (x : M.Rect ι κ) : P.Quoted x α (-P.glow (x*xᴴ) α) :=
  (h.rep v).2 _ _ _

lemma nonpos {X} (p : M.PSD X) : P.glow X α ≤ 0 := by
  obtain ⟨x,rfl⟩ := p.gram
  exact neg_nonneg.mp (h.quote_glow v x).nonneg

lemma square (z : M.Probe ι) :
    P.main z α = ↑(P.glow (M.square z) α) := by
  rw [M.square_col, (Quoted.col_iff z).mp (h.quote_glow v _), neg_neg]

lemma hire {z φ} (g : P.Hire z φ) :
    φ α = ↑(P.glow (M.square z) α) :=
  (Parlor.Hire.agree_cut g (P.hires z) h.seen).trans (h.square v z)

lemma eq {Z : M.Sq ι} (herm : Z.IsHermitian)
    (E : ∀ z, P.main z α = ↑(M.eval Z (M.square z))) : P.form α = Z :=
  M.ext_square (h.herm v) herm fun z => EReal.coe_eq_coe_iff.mp
    ((h.square v z).symm.trans (E z))

end Clear
end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
