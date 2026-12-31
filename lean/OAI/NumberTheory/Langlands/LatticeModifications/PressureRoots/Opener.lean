module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Installments

/-!
# Rank in the open region

Transfer estimates from refinements (using pull compatibility of
prices and ledger) and from perturbations, to derive rank against
any admissible target from the `Ward.Local`-style estimates.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open AG Wall Filter
open scoped Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}

@[expose] public noncomputable section

variable {I : Type} {Y : I → Type} {Ω : Type} [MeasurableSpace Ω]

structure Office (A : Ordnance S) (Y : I → Type) where
  σ : ℝ
  pool : A.bunker.Ledger
  Good : A.Rig → Prop
  L (X : A.Rig) : Good X → EPicR X.farm.special.gd
  prices (X : A.Rig) : VDivR X.farm.param → Price Y

namespace Office
variable (o : Office A Y)

abbrev column (hx : o.Good X) : Column X :=
  ⟨o.pool.crop X, o.σ, o.L X hx⟩

def cost (hx : o.Good X) (h g : VDivR X.farm.param) (u) (J) :=
  let c := o.column hx
  o.σ * ∑ i, if u < c.level (h-g) i then c.C.load J i else 0

variable (a : Assay Y Ω) (q : Filter I) (r : I → Reading Ω)

structure CanOpen : Prop where
  paid : o.pool.Paid
  up {X X' : A.Rig} : o.Good X → X ≤ X' → o.Good X'
  prices {X X' : A.Rig} (f : X.Arrow X') (h) :
    o.prices _ (f.transplant.fee h) = o.prices _ h
  polar {X X' : A.Rig} (f : X.Arrow X') (hx : o.Good X) (hx' : o.Good X') (h) :
    (o.column hx').polar (f.transplant.fee h) =
      EPicR.pull f.transplant.map ((o.column hx).polar h)
  seen {X : A.Rig} (hx : o.Good X) (h g u J) :
    0 ≤ u →
    (∀ i, u < (o.column hx).level (h-g) i → Farm.Mild ((o.column hx).C.row i) J) →
    J - (o.column hx).polar h ∈ X.farm.special.gd.weak →
    a.Rank q r (o.prices X h) (o.prices X g) u (o.cost hx h g u J)

end Office
end

variable {I : Type} {Y : I → Type} {Ω : Type} [MeasurableSpace Ω]
  {a : Assay Y Ω} {q : Filter I} {r : I → Reading Ω}


private lemma rank_limit {b c : Price Y} {u : ℝ} {z : ℝ → ℝ}
    (cont : Continuous z) (h : ∀ t, 0 < t → a.Rank q r b c u (z t)) :
    a.Rank q r b c u (z 0) := by
  have lim : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) := cont.continuousWithinAt
  obtain ⟨m, -, d⟩ := (h 1 one_pos).1
  refine ⟨⟨m, ge_of_tendsto lim ?_, d⟩, fun t ht => ge_of_tendsto (lim.const_mul t) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨p,hp,e⟩ := (h x hx).1
    have : m = p := (uniqueDiffWithinAt_Iio _).eq_deriv _ d e
    exact this.trans_le hp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h x hx).2 _ ht

namespace Office.CanOpen
variable {o : Office A Y} (ok : o.CanOpen a q r)
include ok

private lemma continuous_cost (hx : o.Good X) (h g u J M) :
    Continuous fun e : ℝ => o.cost hx h g u (J + e • M) := by
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  split
  · exact continuous_load (ok.paid.honest _) ..
  · exact continuous_const

private lemma pull_cost {X' : A.Rig} (f : X.Arrow X') (hx : o.Good X)
    (hx' : o.Good X') (h g u J) :
    o.cost hx' (f.transplant.fee h) (f.transplant.fee g) u
      (EPicR.pull f.transplant.map J) = o.cost hx h g u J := by
  unfold cost
  rw [← map_sub]
  have eq := ok.paid.load f.move J (fun v => if u < v (h-g) then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at eq
  exact congrArg (o.σ * ·) eq

private lemma opened {b J} (w : OpenWall X b J)
    (hx : o.Good X) (h g : VDivR X.farm.param) (u) (hu : 0 ≤ u)
    (trigger : b = Column.trigger X h g u)
    (add : J - (o.column hx).polar h ∈ X.farm.special.gd.weak) :
    a.Rank q r (o.prices X h) (o.prices X g) u (o.cost hx h g u J) := by
  induction w with
  | seen ht =>
      subst_vars
      exact ok.seen _ _ _ _ _ hu (fun i hi =>
        ht _ (((o.column hx).positive_trigger ..).mpr hi)) add
  | pull f _ ih =>
      let hx' := ok.up hx ⟨f⟩
      rw [← ok.pull_cost f hx hx', ← ok.prices f h, ← ok.prices f g]
      refine ih _ _ _ ?_ ?_
      · rw [trigger, Column.trigger, Column.trigger, map_sub, map_sub, map_smul,
          f.scalar]
      · rw [ok.polar f hx, ← map_sub]
        exact GD.weak_pull _ add
  | @approx X _ J M hm _ ih =>
      rw [show J = J + (0:ℝ) • M by simp]
      refine rank_limit (ok.continuous_cost ..) (fun e he => ih e he hx h g trigger ?_)
      rw [add_sub_right_comm]
      exact X.farm.special.gd.weak.add_mem add (X.farm.special.gd.weak.smul_mem he.le hm)

public theorem rank (hx : o.Good X) (h g u) (hu : 0 ≤ u)
    (w : OpenWall X (Column.trigger X h g u) ((o.column hx).polar h)) :
    a.Rank q r (o.prices X h) (o.prices X g) u ((o.column hx).bill h g u) := by
  have eq : o.cost hx h g u ((o.column hx).polar h) = (o.column hx).bill h g u := by
    simp only [cost, Finset.mul_sum, mul_ite, mul_zero]
    rfl
  rw [← eq]
  refine ok.opened w _ _ _ _ hu rfl ?_
  rw [sub_self]
  exact X.farm.special.gd.weak.zero_mem

end Office.CanOpen
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
