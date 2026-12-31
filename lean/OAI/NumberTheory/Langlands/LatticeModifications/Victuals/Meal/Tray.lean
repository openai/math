module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Crust
public import OAI.NumberTheory.Langlands.AG.EStamp.Stamp

/-!
# Etch a bite
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}
variable {M : Farm O} (r : EStamp M.gd)

private lemma read_price (sub : r.stamp.ideal.vanishing ⊆ M.param.sec.zeroSet) :
    ∃ v : VDivR M.param, RealCoeff.Rational v ∧ M.cl v = price r ∧
      ∀ z : M.param.Touch, z.eval v = z.A.vIdeal (r.stamp.ideal.val z.x) := by
  have vert : r.Vertical M.param := by
    intro A x hx
    refine (r.stamp.ideal.val_eq_top x).mpr fun p mem => ?_
    have := (M.param.point_zeroSet x p).mp (sub mem)
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ this hx)
  refine ⟨_, RealCoeff.rational_of vert.toVDiv, ?_, fun z => ?_⟩
  · change EPicR.pull M.gdSp (VDivR.cls (RealCoeff.of vert.toVDiv)) = _
    rw [VDivR.cls_of]
    change EPicR.pull M.gdSp (RealCoeff.of r.L.dual.cls) = _
    rw [ELine.cls_dual, map_neg]
    rfl
  · rw [z.eval_of]
    have e := (VHeight.ofIdeal_stamp vert.extends_sec).symm.trans
      (VHeight.ofIdeal_ofSec_sec r.stamp)
    exact congrArg (fun h => h z.A ⟨z.x, z.hx⟩) e

private lemma meal [StampAPI] (day : M.Day d) (cold : M.Climate)
    {N : Farm O} (f : M.Map N) (hf : f.Level)
    {s : EStamp N.gd} {n : ℕ}
    (e : r.stamp.ideal = (crust s n).pull f.map) (pos : 0 < u) :
    ∃ v : VDivR M.param, RealCoeff.Rational v ∧
      (∀ z : M.param.Touch, z.eval v = u * (bite s n (f.drop hf z) / u)) ∧
      let L := EPicR.pull f.special.gdMap (price s) - M.cl v
      ∀ z : M.param.Touch, bite s n (f.drop hf z) < n → Farm.Mild z L ∧ Farm.Mild z (-L) := by
  have sub : r.stamp.ideal.vanishing ⊆ M.param.sec.zeroSet := by
    rw [e, QIdeal.vanishing_pull, ← param_center f]
    exact Set.preimage_mono (sub_crust ..)
  obtain ⟨v, rat, pr, eq⟩ := read_price (M := M) r sub
  have ev (z) : z.eval v = bite s n (f.drop hf z) := by rw [eq, e]; rfl
  refine ⟨v, rat, fun z => (ev z).trans (mul_div_cancel₀ _ pos.ne').symm, ?_⟩
  let c := (n : ℚ) • VDivR.scalar M.param - v
  have cap (z : M.param.Touch) : z.eval c = n - bite s n (f.drop hf z) := by
    unfold c
    rw [Nat.cast_smul_eq_nsmul, map_sub, map_nsmul, z.eval_scalar, ev, nsmul_one]
  have hc : c.Eff := by
    refine day.rows.some.eff
      (((VDivR.eff_scalar _).rational.smul _).sub rat) fun j => ?_
    change 0 ≤ (day.rows.some.row j).eval c
    rw [cap]
    exact sub_nonneg.mpr (bite_le ..)
  have air : r.stamp.Air M.gd :=
    ⟨cold.toClean.charted, cold.fresh.toAiry,
      cold.toClean.dense.mono (Set.compl_subset_compl.mpr sub), r.invariant⟩
  rw [pull_price, pr]
  refine fun z hz => garnished air day ?_ hc ?_
    (by rw [cap]; exact sub_pos.mpr hz)
  · rw [e]
    change (s.stamp.pull f.map).ideal ≤ _
    rw [QIdeal.Stamp.ideal_pull]
    exact QIdeal.pull_mono _ le_sup_left
  · intro y hy
    refine ⟨VHeight.ofIdeal_ne sub y.A y.x y.hx, ?_⟩
    rw [cap] at hy
    rw [e]
    exact (stale _ _ _ (sub_pos.mp hy)).le

def lift (Y : Model O T) (u : ℝ) : EPicR Y.special.gd →ₗ[ℝ] (till Y u).Horizon :=
  LinearMap.pi fun (i : Station Y) => EPicR.pull i.down.special.gdMap

variable [StampAPI] [LiftAPI R.toGround] [PrincipalizeLaw S] [SeasonAPI S]

lemma etch_bite (h : Y.Season d) (pos : 0 < u) (s : EStamp Y.farm.gd) (n : ℕ) :
    (till Y u).Etch (lift Y u (price s)) (fun z => bite s n z / u) {z | bite s n z < n} := by
  apply etch h
  refine (wash (.id Y) h (fg_crust s n) (sub_crust s n) (keeps_crust s n)).mono
    fun i ⟨r, e⟩ => ?_
  exact meal r (i.season h).day (i.season h).climate i.down.farmMap rfl (s := s) (n := n) e pos

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
