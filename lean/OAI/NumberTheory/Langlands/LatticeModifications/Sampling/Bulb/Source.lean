module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Foot
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Edge
public import OAI.NumberTheory.Langlands.AG.EulerPositive
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Calibrating at the source

Top dimension, selection and the power factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall

variable {G : Ground} {σ ρ : Type} [Finite σ] [Finite ρ] {D : Raw G σ ρ}

lemma cardI : Nat.card (I σ ρ) = Nat.card (J σ ρ) + 1 := by
  let := Fintype.ofFinite (J σ ρ)
  simp [I, Nat.card_eq_fintype_card]

namespace Root.FieldView

variable {M : Root D} {H : Geometry D} (W : M.FieldView H)
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Kit G.k] [AffineEtaleAPI G.k]
  [ChartDimAPI G.k]

variable [Good (Spec D.R)]

include W

lemma dimension : DimLE H.Y (Nat.card (J σ ρ)) := by
  let d := Nat.card (I σ ρ)
  have hu := H.perfect.charted.openImm H.opened
  have hv : Bound (G.meadow (I σ ρ)) d := by
    have he : PerfectEquiv G.p (G.meadowFlat (I σ ρ)) :=
      (PerfectEquiv.of_isIso _ _).comp (.proj _ _)
    intro x _
    rw [mem_dimLE, ← iDim_eq_of_dimCl (dimCl_of_homeo he.isHomeomorph.homeomorph x)]
    exact bound (space_smooth G.k (I σ ρ)).flat (Set.mem_univ _)
  have : Good (G.unitFlat (I σ ρ)) := (space_smooth G.k (I σ ρ)).rep.source
  have := (meadow_equiv G (I σ ρ)).proper.rep.source
  have := W.chart_flat.rep.source
  have du : DimLE H.U d :=
    (dim_le_nat (CycleAPI.dim_finite _) _).mpr (bound_flat W.chart_flat hv)
  have dx := hu.dimLE_dense H.perfect.charted H.dense du
  have hits := hu.hits_dense H.perfect.charted H.dense dx
  have := H.closed.bproper.rep.source
  refine (dim_le_nat (CycleAPI.dim_finite _) _).mpr (fun x _ => ?_)
  rw [mem_dimLE, ← iDim_eq_of_dimCl (H.special.charted.dimCl_immersion
    H.perfect.charted (ChartDimAPI.closed_immersion H.closed) x)]
  have le := dx.iDim_le (ptMap H.i x)
  have ne : iDim (ptMap H.i x) ≠ (d : ℤ) := by
    intro e
    have m := hits ((dx.hasDim_iff _ _).mpr e)
    rw [H.complement, ← H.range] at m
    exact m (Set.mem_range_self _)
  rw [show d = _ from cardI] at le ne
  omega

variable [ChartChow G.k] [ChartNormalization G.k]

lemma selected {a b} (ab : H.Lands a b) (edge : Edge D.ts H.i) :
    Selects (Nat.card (J σ ρ)) (ptMap H.i ⁻¹' D.sel) ((eulerAt D.ts H.i).eval a) b := by
  have := edge.proper.rep.source
  have du := edge.grade ab.a_grade
  rw [cardI, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at du
  obtain ⟨u, du, eu⟩ := Cy.classMap_surj du
  obtain ⟨v, dv, ev⟩ := Cy.classMap_surj ab.b_grade
  refine ⟨u, du, v, dv, eu, ev, fun x e => ?_⟩
  have h := W.dimension
  have dx := (h.hasDim_iff ..).mpr e
  rw [← topCoeff_class H.special h x dx du, ← topCoeff_class H.special h x dx dv, eu, ev]
  exact ⟨ab.selected x dx, ab.excluded x dx⟩

end Root.FieldView

namespace Root

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Kit G.k] [AmpleAPI] [ChartedAPI G.k]
variable (M : Root D) (H : Geometry D) [Good H.Y]

lemma budget (b : CH H.Y) :
    M.scale * localDegree (M.specialMap H) H.y b (fundamental _) =
      M.q * ((M.q : ℚ)^Nat.card ρ * H.budget b) := by
  let := Fintype.ofFinite σ
  let := Fintype.ofFinite ρ
  let f := Spec.map (tune G.k M.pitch)
  let g := plane G.k (J σ ρ)
  have cut : H.i ≫ D.cut = (M.specialMap H ≫ f) ≫ g := by rw [Category.assoc]; exact M.cut H
  have pos : ∀ i, 0 < M.pitch i
    | .inl _ => M.pos
    | .inr _ => Nat.one_pos
  have iso : IsolatedAt f (H.y ≫ M.specialMap H) := by rw [special_site]; exact tune_iso pos
  have dp := plane_smooth G.k (J σ ρ)
  have ds := space_smooth G.k (J σ ρ)
  have := dp.rep.source
  have := ds.rep.source
  rw [Geometry.budget, cut,
    localDegree_comp ((M.iso_special H).comp iso) (isolated_open (.of_isIso g) _) _
      dp.duality ds.duality,
    cost_iso g ds, mul_one,
    localDegree_comp (M.iso_special H) iso _ dp.duality dp.duality,
    special_site, (tune_cost pos).2]
  simp [scale, I, J, Fintype.prod_sum_type, pitch, Nat.card_eq_fintype_card, pow_add]
  ring

end Root
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
