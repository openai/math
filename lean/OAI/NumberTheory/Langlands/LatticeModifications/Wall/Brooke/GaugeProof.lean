module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
import OAI.NumberTheory.Langlands.AG.Well.Centered
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.River
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Orientation calibration with parameter Euler

Use Centered with a singleton coordinate, passing to the perfected line.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

open locus SupMul Well

section
variable {k : Type} [Field k] {X : Space k}
variable [ChowBM k] [Biv (Space k)] [Orientation k]
variable [CycleAPI k] [FlatAPI k] [TotalChowAPI k]

private lemma unary {α : AbsOp X} {x : Unit → (QC.unit X).Sec} {o : pt k ⟶ X}
    (h : Centered α x [()] o) (c : Carries o (Set.range (ptMap o))) :
    α.chain (eulerAt (x ()) o) = Op.unit _ := by
  have h1 := QC.unit_isLine X
  have hz : (x ()).zeroSet ⊆ zeros x [()] := Set.subset_inter subset_rfl (Set.subset_univ _)
  rw [h.range] at c
  have m : eulerList x [()] = eulerOn (x ()) (zeros x [()]) := by
    erw [← wide_id c.closed (eulerList x [()]),eulerList,eulerList,wide_pair,
      cross_left ((x ()).isClosed_zeroSet h1.isBundle) isClosed_univ c.closed hz,erase_unit,
      act_one c.closed, wide_single h1 _ c.closed hz]
  apply (Op.post_bijective ((proper c.closed).rep.comp h.rep) c.bequiv (Subsingleton.elim ..)).1
  dsimp only
  refine Eq.trans ?_ h.cost
  rw [m, ← eulerAt_map h1 _ c hz]
  exact (Op.thenAs_post _ _ h.rep c.bequiv.proper (proper c.closed).rep c.map_incl _ _ _).symm

end

variable {R : Roster}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [CycleAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k] [R.toGround.Basis]

private lemma centered_line :
    Centered R.lineOp (fun _ => clockSec R) [()] R.origin := by
  let x : Unit → (QC.unit (R.unitFlat Unit)).Sec := AffSpace.coord _
  let a := R.lineMeadow.hom
  let b := R.meadowFlat Unit
  let y := fun i => (x i).pull b
  have e (i) : (y i).pull a = clockSec R := by
    refine QC.Sec.ext (fun _ z => ?_)
    exact congrArg (fun p => p.2 i) (R.meadowFlat_app Unit (a.app z))
  have hc : Coords (toPt _) x [()] := .aff _ (by simp) (by simp)
  have h : Centered (flatOp (toPt _)) x [()] ((R.origin ≫ a) ≫ b) := by
    apply Centered.of_coords hc
    intro A i _
    change ((y i).pull a).eval _ = _
    rw [e]
    exact map_zero (core.proj R.p A).hom
  have hb : PerfectEquiv R.p b :=
    (PerfectEquiv.of_isIso _ _).comp (.proj _ _)
  have hm : Centered (R.meadowOp Unit) y [()] (R.origin ≫ a) := by
    rw [Ground.meadowOp_eq]
    exact h.equiv _ hb.isHomeomorph.injective rfl
  rw [Ground.lineOp, Ground.chartOp, flatOp_iso, ← funext e]
  exact hm.equiv _ (ptHomeo R.lineMeadow).injective rfl

theorem gauge [Bay R] [ChartedAPI R.k] [CarrierAPI R.k] [Good (pt R.k)] [AngleLaw R] :
    Gauge R := by
  have := (Bay.line (R := R)).qcSepScheme
  have c : Carries R.origin (Set.range (ptMap R.origin)) :=
    CarrierAPI.carries (.of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated)
  have e : (clockSec R).zeroSet ⊆ Set.range (ptMap R.origin) := R.range_origin.ge
  let := AngleLaw.meadow (R := R)
  exact {
    raw := fun S l _ => by
      rw [S.overhead_dim]
      exact (AngleLaw.atlas S l).degree
    line := R.line_strong.degree
    tick_degree := eulerAt_degree (QC.unit_isLine _) _ c e
    cancel := unary centered_line c
    farm := fun _ s => eulerAt_base (QC.unit_isLine _) _ c e s
  }

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
