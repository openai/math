module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicBasic

/-! # Mosaic dimensions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type} {w : List (Step n E)}

namespace Polygon

variable (b : Polygon w)

/-- Non-idle edge. -/
def Active (i : b.Edge) : Prop := (b.step i).factor = b.factor

lemma active_iff (i : b.Edge) :
    b.Active i ↔ (w.get (b.edge i)).factor = b.factor := by rw [Active, step_factor]

lemma dim_piece {i : b.Edge} (hi : (b.step i).factor = b.factor) :
    b.wt i * (n - b.wt i) = (w.get (b.edge i)).dim := by
  cases d : (b.step i).down
  · rw [b.wt_up hi d, Nat.sub_sub_self (b.step i).rank_le, b.step_rank, Nat.mul_comm]
    rfl
  · rw [b.wt_down hi d, b.step_rank]
    rfl

end Polygon

namespace Mosaic

variable (a : Mosaic w)

/-- Block-active edges. -/
abbrev Active := (b : a.Block) × {i // b.val.Active i}

lemma active_bijective : Function.Bijective
    (fun x : a.Active => x.1.val.edge x.2.val) := by
  constructor
  · rintro ⟨b,i,hi⟩ ⟨c,j,hj⟩ (e : b.val.edge i = c.val.edge j)
    rw [Polygon.active_iff, e] at hi
    rw [Polygon.active_iff] at hj
    have : b = c := Subtype.ext
      (a.unique b.property c.property (hi.symm.trans hj)
        (e ▸ b.val.holds_edge i) (c.val.holds_edge j))
    subst c
    have := b.val.edge_injective e
    subst j
    rfl
  · intro i
    obtain ⟨b, hb, h, h'⟩ := a.cover i
    obtain ⟨j, rfl⟩ := b.exists_edge h'
    exact ⟨⟨⟨b,hb⟩, j, (b.active_iff j).mpr h.symm⟩, rfl⟩

def activeEquiv : a.Active ≃ Fin w.length :=
  Equiv.ofBijective _ a.active_bijective

lemma dim_twice (a : Mosaic w) :
    2 * a.dim = ∑ i, (w.get i).dim := by
  classical
  rw [← a.activeEquiv.sum_comp, Fintype.sum_sigma, dim, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨b, hb⟩ -
  change 2 * FlagShape.dim b.wt = ∑ i : {i // b.Active i}, (w.get (b.edge i)).dim
  rw [FlagShape.dim_twice, a.total b hb]
  let f (i : b.Edge) := b.wt i * (n - b.wt i)
  change ∑ i, f i = _
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun i : b.Edge => b.Active i) f]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
  · exact Finset.sum_congr rfl fun i _ => b.dim_piece i.2
  · exact Finset.sum_eq_zero fun i _ => by unfold f; rw [b.wt_other i.2, zero_mul]

end Mosaic
end OAI.NumberTheory.Langlands.LatticeModifications
