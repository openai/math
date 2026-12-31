module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Fleet.IncomePool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeChanges

/-!
# Reading prices through a venue family

We use this for checking which width readings are being used to give a
rank price, in particular the price used for the creation clause. Applied
with the venue family of terminal booths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open AG AG.Space Lab _root_.CategoryTheory DG Filter Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
  {d : Dial S σ} {V : Venue (orthant σ)}

variable {I : Type} {W : I → Venue (orthant σ)}
  (U : UFrame I) (F : V.C ⟶ (Venue.mix U W).C)
  (r : ℝ) (q : (A.alcove d).Bounty V)
  (p : ∀ j, (A.alcove d).Bounty (W j))

/-- Price through a family of price readings. -/
structure Recalls : Prop where
  reaches (X : V.C.Obj) :
    ∃ l, Nonempty ((Catalog.family U W).bup.ob l ≅ F.h.obj X)
  price [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    {i : R.I} {n : ℕ}
    (st : ∀ e, e ≤ (S.profile i).dim → WTProgram.State A d i n e)
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word)
    (chip)
    {X : V.C.Obj} {l}
    (a : (Catalog.family U W).bup.ob l ≅ F.h.obj X) :
    Tendsto (fun j => r⁻¹ • (p j).price i n made (l.1 j) chip) U.f
      (𝓝 (q.price i n made X chip))

variable {U F r p}

set_option backward.isDefEq.respectTransparency.types false in
lemma Fleet.recalls [Price.InitialAPI] [BookLaw]
    {T} (h : Fleet U p T)
    (v : V.Staffed)
    (f : V.Passport (Venue.mix U W) (.id _) r F) :
    Recalls U F r ((group U p).back F r) p where
  reaches _ := h.crew.stock.inPrint.valid.exists_rep _
  price st made chip _ _ a := by
    simp only [price_apply, Finset.smul_sum]
    refine tendsto_finsetSum _ fun e he => ?_
    rw [h.group_pays.income_back (st e (Finset.mem_Iic.mp he)) f _ v h.crew.mix,
      DMap.collect_apply]
    exact (h.tendsto_income (st e (Finset.mem_Iic.mp he)) _ a).const_smul _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
