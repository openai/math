module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Spec
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.Pure
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Cup.Slim
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots

/-!
# Purity for models with ordinary ambient normalization
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {P : Payload R.k} {W : M.Skiff P} {C : Cadastre S} {D : Setting R}
  {r : Reading D O} {ν : D.Trace} {z : M.Crop}
  [QPFlatAPI R.k] [ChartDimAPI R.k] {Q : Space R.k} {g : P.space ⟶ Q}

variable (h : Calibrated C r ν W z) (v : Via W g)

include h v

private lemma total : PureDim M.space (dim S O.level P.dim) := by
  have F := h.valid.fertile
  have t0 := F.chart.t0
  let s := M.param.sec.zeroSetᶜ
  have o : IsOpen s :=
    (M.param.sec.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl
  let j := (M.space.onSet s).ι
  have cj := F.chart.openImm (openImm_onSet o)
  obtain ⟨U,u,hu,sur⟩ := cj.atlas
  have hu₁ := hu.comp (openImm_onSet o).etale
  have hu₂ := v.charts _ hu₁ (by
    rintro _ ⟨y,rfl⟩
    rw [ptMap_comp]
    exact (range_ptMap_onSet s).subset (Set.mem_range_self _))
  have dj : DenseRange (ptMap j) := by
    rw [DenseRange, range_ptMap_onSet]
    exact F.good.dense
  intro x hx
  obtain ⟨y,hy⟩ := cj.hasDimAtlas.dense_lift dj x
  obtain ⟨y,rfl⟩ := sur y
  have eq : ptMap (u ≫ j) y = x := by rw [ptMap_comp]; exact le_antisymm hy (hx hy)
  subst x
  have p := v.origin.flat.pureDim.of_homeo v.origin.pe.isHomeomorph.homeomorph.symm
  have C := v.origin.perf.charted
  rw [hu.charted.dimCl_etale F.chart hu₁.etale y, ← hu.charted.dimCl_etale C hu₂.etale y]
  exact p _ ((hu.charted.min_etale C hu₂.etale y).mpr
    ((hu.charted.min_etale F.chart hu₁.etale y).mp hx))

private lemma on_special (x : M.special.space.Pt) (hx : IsMin x) :
    HasDim x (O.fdim z.dim) := by
  have F := h.valid.fertile
  have cut : dimCl (ptMap M.spIncl x) + 1 = dim S O.level P.dim := by
    refine F.chart.cut_dim (L := ⟨_, QC.unit_isLine _⟩) (s := M.param.sec) ?_ (total h v) ?_
    · simpa only [QC.Sec.zeroSet_eq, compl_compl] using F.good.dense
    · change Minimal (· ∈ M.param.sec.nonvanishingᶜ) _
      rw [← QC.Sec.zeroSet_eq, ← F.range]
      refine ⟨Set.mem_range_self x, ?_⟩
      rintro _ ⟨y,rfl⟩ e
      exact F.le_iff.mpr (hx (F.le_iff.mp e))
  rw [F.stage.charted.dimCl_immersion F.chart (ChartDimAPI.closed_immersion F.closed)] at cut
  have a : O.fdim z.dim = (Fintype.card (S.Full O.level) + P.dim : ℕ) := by
    rw [h.dim]; have := v.dim_eq; unfold dim at this; omega
  have e : dimCl x = (Fintype.card (S.Full O.level) + P.dim : ℕ) :=
    ENat.add_left_injective_of_ne_top (n := 1) (by simp) (cut.trans (by
      simp only [dim, Nat.cast_add, Nat.cast_one]; ac_rfl))
  rw [HasDim, a, dimBound_natCast, e]; rfl

lemma row_index : Components z := by
  have F := h.valid.fertile
  have := F.stage.charted.t0
  have := F.stage.charted.quasiSober
  choose x ex dx using h.top
  have mx i : IsMin (x i) :=
    Cup.top_min F.spdim (h.dim ▸ dx i)
  let f (i) : irreducibleComponents M.special.space.Pt :=
    ⟨_,pt_isMin_iff.mp (mx i)⟩
  have key i y : closure {y} = (f i).val ↔ ptMap M.spIncl y = (z.row i).center := by
    rw [← ex, F.inj.eq_iff]
    constructor
    · intro p
      exact le_antisymm (specializes_iff_closure_subset.mpr p.ge)
        (specializes_iff_closure_subset.mpr p.le)
    · rintro rfl
      rfl
  have bi : Function.Bijective f := by
    constructor
    · intro i j e
      exact (h.covers _ (dx i)).unique (ex i) ((key j _).mp (congrArg Subtype.val e))
    · rintro ⟨s,hs⟩
      obtain ⟨y,hy⟩ := QuasiSober.sober hs.1 (isClosed_of_mem_irreducibleComponents s hs)
      obtain ⟨i,hi,-⟩ := h.covers y (on_special h v y (pt_isMin_iff.mpr (hy.def.symm ▸ hs)))
      exact ⟨i,Subtype.ext (((key i y).mpr hi).symm.trans hy.def)⟩
  exact ⟨on_special h v, Equiv.ofBijective f bi, key⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
