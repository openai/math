module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest

/-!
# Positive cost of horizontal widths
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

lemma Layer.Gilded.pos' (g : O.Gilded) : (1 : ℕ∞) ≤ O.level := by
  exact_mod_cast g.pos

namespace Special
variable (X : Special O)

abbrev landfall : Map (.refl O) X O.land :=
  ⟨X.map,rfl,X.equivariant⟩

lemma hrz_gilded (g : O.Gilded) {w} (hw : S.ValidWidth w) :
    X.hrz w ∈ X.gd.weak := by
  rw [← X.landfall.pull_hrz g.pos']
  exact GD.weak_pull _ (GD.positive_weak (g.price hw))

end Special

namespace Model
variable {M : Model O T}

lemma Polarized.yielding (x : M.Polarized) : ∃ d, M.Yielding d := by
  obtain ⟨L,hL⟩ := x.ample
  exact ⟨-_,1,Nat.zero_lt_one,L, by rw [neg_neg, one_smul],hL⟩

variable [LandAPI S] [ChartedAPI R.k] [GD.TileAPI R.k]

lemma Yielding.gilded {d} (y : M.Yielding d) (x : M.Valid) (g : O.Gilded) :
    M.farm.special.gd.Tiled ∧ ∀ ⦃w⦄, S.ValidWidth w → ∃ ε : ℝ, 0 < ε ∧
      M.farm.hrz w - ε • M.farm.cl d ∈ M.farm.special.gd.positive := by
  have c := x.layer.habit.chart_sp
  have b : O.land.gd.TileBase := GD.tileBase c ((LandAPI.fresh O.spAct).arr c).1
  have s := chart_sp x.charted x.layer
  obtain ⟨n,hn,L,e,a⟩ := y
  let L' := L.line.pull M.farm.gdSp
  let f := M.farm.special.landfall
  have cart := f.cart_of_level rfl
  have t := GD.TileAmple.of_relAmple (a.base M.sp_cart) c s O.land.gd
  refine ⟨g.tiled.transfer b _ cart s L' t, ?_⟩
  intro w hw
  have h := g.tiled.perturb b _ cart s L' t (g.price hw)
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop 0).and h).exists
  have eq : M.farm.cl (n • -d) = EPicR.cls L' := by
    rw [e,Farm.cl,LinearMap.comp_apply,VDivR.cls_of]
    exact EPicR.pull_cls ..
  rw [← eq,map_nsmul,map_neg,smul_neg,f.pull_hrz g.pos'] at h
  refine ⟨r⁻¹ * n,by positivity,?_⟩
  have := M.farm.special.gd.positive.smul_mem (inv_pos.mpr hr) h
  rw [smul_add,smul_neg,inv_smul_smul₀ hr.ne'] at this
  rw [mul_smul,Nat.cast_smul_eq_nsmul,sub_eq_add_neg,add_comm]
  exact this

lemma Yielding.aperture {d} (y : M.Yielding d) (x : M.Valid) (g : O.Gilded)
    {w} (hw : S.ValidWidth w) : ∃ ε : ℝ, 0 < ε ∧
      M.farm.hrz w - ε • M.farm.cl d ∈ M.farm.special.gd.positive :=
  (y.gilded x g).2 hw

end Model

namespace Model.Recast
variable {U : Trait S} {M : Model O T} {N : Model O U} (f : M.Recast N)

lemma pull_hrz (p : (1 : ℕ∞) ≤ O.level) (w) :
    EPicR.pull f.transplant.map (M.farm.hrz w) = N.farm.hrz w :=
  f.special.pull_hrz p w

lemma carries (p : (1 : ℕ∞) ≤ O.level) {d w} {ε : ℝ}
    (h : M.farm.hrz w - ε • M.farm.cl d ∈ M.farm.special.gd.weak) :
    N.farm.hrz w - ε • N.farm.cl (f.fee d) ∈ N.farm.special.gd.weak := by
  rw [← f.pull_hrz p, show N.farm.cl (f.fee d) =
    EPicR.pull f.transplant.map (M.farm.cl d) from f.cl d,← map_smul,← map_sub]
  exact GD.weak_pull _ h

end Model.Recast
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
