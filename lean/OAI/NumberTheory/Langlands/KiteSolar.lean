module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Toss
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteCargo
import OAI.NumberTheory.Langlands.AG.Wing.Crowd

/-! # The solar data from conservation -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Wing

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatCyclesAPI k] [ChowModelAPI k]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {d : ℕ}

lemma FreshDim.full (h : FreshDim X d) : Full (Cy.fundPerf p X) d :=
  have := h.qp
  have f := h.bsmooth.flat
  ⟨Cy.fundPerf_graded p f,Cy.carrier_fundPerf p f,Cy.fundPerf_nonneg p f⟩

end OAI.NumberTheory.Langlands.AG.Wing

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
open _root_.CategoryTheory AG Space AG.Wing
variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}
  {ι : Type} {K : Kite S ι l} {n : ℕ+}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [FlatCyclesAPI R.k] [ChowModelAPI R.k] [ChartChowAPI R.k]

variable {z : Cy (Layer.plain S l).space} {r : ℚ} {t : Cy K.F.Y}

def Toss.solar (hr : Toss z r) (hm : Morning S l) (h : K.Good T n)
    (w : K.F.Lit (Nat.card (S.Full l)) z ((n:ℕ):ℚ) t)
    (f : K.base.Fresh (Nat.card (S.Full l)))
    (U : K.Cargo T n) : U.cloak.Solar where
  valid := U.polarized.toValid
  strict := f.strict.qp.perfection R.p
  bubble := f.bubble.qp.perfection R.p
  dim := by
    have := (hm.sp U.polarized.toValid).1.good
    have := f.strict.qp
    have := f.bubble.qp
    rw [S.solar_dim]
    apply (dim_le_nat (CycleAPI.dim_finite _) _).mpr
    rw [← U.cover]
    exact Set.union_subset
      ((f.strict.full R.p).bound_range _) ((f.bubble.full R.p).bound_range _)
  t := r • t
  x := r • Cy.fundPerf R.p _
  y := r • Cy.fundPerf R.p _
  dt := by
    rw [S.solar_dim, ← Nat.cast_one (R:=ℤ), ← Nat.cast_add]
    exact Submodule.smul_mem _ _ w.full.graded
  dx := by rw [S.solar_dim]; exact Submodule.smul_mem _ _ (f.strict.full R.p).graded
  dy := by rw [S.solar_dim]; exact Submodule.smul_mem _ _ (f.bubble.full R.p).graded
  push := by
    change Cy.classMap _ (Cy.push K.F.π (r • t)) = _
    rw [map_smul,w.push,hr.total]
  cut := by
    have e : U.M.param.sec ^ (n : ℕ) = K.F.δ.pull K.F.π := by
      rw [h.clip]
      refine QC.Sec.ext fun A x => ?_
      refine (map_pow (QC.Sec.evalAlgHom x) U.M.param.sec (n : ℕ)).trans ?_
      let a : R.Coord A := (K.F.π.app x).1
      exact (map_pow (core.proj R.p A).hom a (n : ℕ)).symm
    have rs : Cy.push (U.cloak.s ≫ U.M.spIncl) = Cy.push K.F.rs :=
      congrArg Cy.push U.rs_sp
    have rq : Cy.push (U.cloak.q ≫ U.M.spIncl) = Cy.push K.F.rq :=
      congrArg Cy.push U.rq_sp
    rw [e,rs,rq]
    change Cy.eCut (K.F.δ.pull K.F.π) (r • t) = ((n:ℕ) : ℚ) •
      (Cy.push K.F.rs (r • Cy.fundPerf R.p _) + Cy.push K.F.rq (r • Cy.fundPerf R.p _))
    rw [map_smul,w.cut,map_smul,map_smul,← smul_add,smul_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
