module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Recall
public import OAI.NumberTheory.Langlands.Credited

/-!
# Recall of prices with an intermediate charge on the whole product
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open AG AG.Space _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab _root_.CategoryTheory DG Filter _root_.Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  {d : Dial S σ} {V : Lab.Venue (orthant σ)}

variable {I : Type} {W : I → Lab.Venue (orthant σ)}
  {U : UFrame I} {F : V.C ⟶ (Lab.Venue.mix U W).C}
  {r : ℝ} {q : (A.alcove d).Bounty V}
  {p : ∀ j, (A.alcove d).Bounty (W j)}

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    {i : R.I} {n : ℕ}
    (st : ∀ e, e ≤ (S.profile i).dim → WTProgram.State A d i n e)

include st

set_option backward.isDefEq.respectTransparency.types false in
/-- The intermediate charge can be taken to be the group price. Use the
same finite-sum convergence as in `Fleet.recalls`, now for any object. -/
theorem Recalls.at_price [Price.InitialAPI] [BookLaw] {T}
    (h : q.Recalls U F r p) (ok : Fleet U p T)
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word) (chip) :
    (Catalog.family U W).bup.RecallsAt F.h.obj r⁻¹
      (fun j t => (p j).price i n made t chip)
      (fun t => q.price i n made t chip) := by
  have tendsto {X} {l} (a : (Catalog.family U W).bup.ob l ≅ X) :
      Tendsto (fun j => (p j).price i n made (l.1 j) chip) U.f
        (𝓝 ((group U p).price i n made X chip)) := by
    simp only [price_apply]
    exact tendsto_finsetSum _ fun e he =>
      ok.tendsto_income (st e (Finset.mem_Iic.mp he)) _ a
  refine ⟨h.reaches, (fun t => (group U p).price i n made t chip), ?_,
    fun _ => tendsto (.refl _), ?_⟩
  · intro _ _ _ triangle
    simp only [price_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e he =>
      ok.group_pays.income_isCharge (st e (Finset.mem_Iic.mp he)) _ ok.crew.mix triangle
  · intro x
    obtain ⟨_, ⟨a⟩⟩ := h.reaches x
    exact tendsto_nhds_unique ((tendsto a).const_smul _) (h.price st made chip a)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
