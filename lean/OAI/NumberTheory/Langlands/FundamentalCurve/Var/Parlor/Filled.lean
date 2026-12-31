module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Domain

/-!
# Glow degree at PD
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

variable [MetricSpace L] [RankMetric L] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable {Y Z : M.Sq ι} {β : L}
variable (v : V.Resident)
include v


lemma closed_rate (p : M.PD Y) (r : ℝ) :
    IsClosed {α | P.Clear α ∧ r ≤ P.glow Y α} := by
  obtain ⟨x,rfl⟩ := p.psd.gram
  rw [← closure_subset_iff_isClosed]
  intro α h
  have s : P.Seen α := closure_minimal
    (fun _ (k : _ ∧ _) => k.1.seen) isClosed_closure h
  have b (t) (pt : 0 ≤ t) : P.charge x t t α ≤ -r :=
    closure_minimal (fun β (k : _ ∧ _) => le_trans ((k.1.quote_glow v x).cap pt pt)
      (neg_le_neg k.2))
      (isClosed_le (cont_charge x pt pt) continuous_const) h
  obtain ⟨k,q,l⟩ := Quoted.ofBound b
  have c := q.clear v s p
  rw [q.unique (c.quote_glow v x)] at l
  exact ⟨c,neg_le_neg_iff.mp l⟩

omit v [CutOK L] [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] in
private lemma rank_usc_swap {f : L → EReal} (h : UpperSemicontinuous f) :
    letI := Ranked.metricSpace L; UpperSemicontinuous f := by
  cases metric_eq_ranked (m := (inferInstance : MetricSpace L))
  exact h

variable (P)

lemma degree (p : M.PD Y) :
    ∃ φ : Degree L, (∀ α, P.Clear α → φ α = ↑(P.glow Y α)) ∧
      ∀ α, ¬ P.Clear α → φ α = ⊥ := by
  classical
  let f α : EReal := if P.Clear α then ↑(P.glow Y α) else ⊥
  have rel (r : ℝ) (α) : (r:EReal) ≤ f α ↔ P.Clear α ∧ r ≤ P.glow Y α := by
    unfold f; split <;> simp_all
  have u : UpperSemicontinuous f := by
    intro α b h
    obtain ⟨r,h1,h2⟩ := EReal.exists_between_coe_real h
    filter_upwards [(closed_rate (P := P) v p r).isOpen_compl.mem_nhds
      (show ¬(P.Clear α ∧ r ≤ P.glow Y α) by rwa [← rel,not_le])] with β hβ
    exact (not_le.mp ((rel _ _).not.mpr hβ)).trans h2
  refine ⟨⟨f,?_,?_,⟨0,?_⟩,?_,rank_usc_swap u⟩, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  · simp [f,P.clear_bot,P.glow_bot v]
  · simp [f,P.clear_top]
  · intro α
    unfold f; split
    · exact EReal.coe_le_coe_iff.mpr ((‹P.Clear α›).nonpos v p.psd)
    · exact bot_le
  · intro α β
    by_cases h : P.Clear α
    · by_cases k : P.Clear β
      · simp only [f, ite_eq_left h,ite_eq_left k,ite_eq_left (h.sup k),ite_eq_left (h.inf k),← EReal.coe_add]
        exact EReal.coe_le_coe_iff.mpr (h.supermod v k p.psd)
      · simp [f,k]
    · simp [f,h]

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
